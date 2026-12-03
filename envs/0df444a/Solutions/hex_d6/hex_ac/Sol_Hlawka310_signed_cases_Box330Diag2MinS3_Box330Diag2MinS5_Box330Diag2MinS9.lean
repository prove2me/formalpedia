-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag2MinS3_Box330Diag2MinS5_Box330Diag2MinS9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:49:36.658264+00:00
-- url     : https://prove2.me/submissions/c9aad270-3dfa-4b17-bc7b-23bb5eb8b0a4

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[874893928702220564686716863505738307861812347332722837123328422618512822778996500497632169063952631643430541252068043306776141941147862739777483171162564786692094013891305696356565912637775732285547225407859420932784920007426763394278064017895782602087236885995736616092885009275449703576767530074730037592964198878753292862152864794224959628691095979404385684684692113224920240620287825145201157799287727271017924,
  363230136001540897223534474447601333364603986809317179340467895157240137480672635536439965758471127852713797368293726449052696197057128210890233817137356554865939430916385284511663680370401675007807443878001534167369727956097630262456570588952063477056054822250404888411295257536885054205514656292765965378546091025435009509640556753144507324046677643797928583985923478637807757150953919305196922823461973927493114,
  918984546042795023255429255301336030629033533283721669188970522397957667226020854606030830056121535542665170441138608375248626728106637174727135202832258434884329597163620216019228230659784814340351897071714167681478492547551312175116628682182475177077657357856193722843811993321320658667785813704317601063815962207546385425711564885671028031086613617704452918456145196990928042133763322462037544334701383895670791,
  374628092567703174845610911867539422517364678503073724407527125228762628208606741586654167607896627200964584585916015526678424045156115020215235024229460761074254707501471253458360809037366219595398475138074608489155189897443157849504400702330569604831244771964696422320633929270721577061535382594303665219789658105997432430526931059983521051411636649856166394562419485745792289139144729344668173554407159783874481,
  980737662946698578168261496271910579499674581449233542950611591747342975543592999751199307567260877944942152656356413091117587519078094567785868812034149874082847107942026730677209396507696908875072446345501950834338682735243237618788468628482867064014031618077624055253394620318145065154543535307027083410549933530853567524757170745703179456732068663766170321304034876145430720861363725202169665900113129389162930,
  373196504665382776796150308401916638612410415687440048156685879399457060539941683397618986153432765871905689389511155533973527631780966762986416379019181377762632808369920342268104855941392113869591122976092768822482174388771622120513770914342628515096425190532464579261868150092365702083280856724173486899413223699805501620357078461700277368690562776869710817618274324604827673576501159737323118521807473830586889,
  872573179052556098466179378942073409432617820643543490879441892988022507145683287283919010500638287679221954305218128603434723030481789908187851859096102393574792496589616876339353704487951612163056824524832701481435481711982450138092025621025889882076411674733808269031833462293667674606853789870806501921776602129218713843588042668312360447016820265086565107702258346843457378375749669170658940933649811624390494,
  119287890043226434854881309350741029456608173698299336680823255358994916016421547544998657255715188554401964190165692929118755182906097852488960800752419526]

private def model_packet0 : ClippedChartReplay 128 118 11 1 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002123/5000000000000:ℚ),(22527/25000000:ℚ),(48897/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002123/5000000000000:ℚ),(48897/12500000:ℚ),(48897/12500000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998118327123/5000000000000:ℚ),(173061/25000000:ℚ),(90097/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000002123/5000000000000:ℚ),(48897/12500000:ℚ),(22527/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999247426031/1000000000000:ℚ),(346081/50000000:ℚ),(346081/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998118327123/5000000000000:ℚ),(173061/25000000:ℚ),(39113/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998118327123/5000000000000:ℚ),(39113/10000000:ℚ),(173061/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(1496643/50000000:ℚ),(97693/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003293/5000000000000:ℚ),(1692231/100000000:ℚ),(48897/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4983736815793/5000000000000:ℚ),(1690491/100000000:ℚ),(1496643/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003293/5000000000000:ℚ),(1692231/100000000:ℚ),(1692231/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(878255359/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(878255359/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(878255359/5000000000000:ℚ)⟩],![⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(878255359/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(878255359/5000000000000:ℚ),(878255359/5000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 118 11 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303055179756745709211173756517390712142797432781601258046646154799017056024379462134446098006707972975200839029820568819768207353829661561823037873192549877313244069269880392345781158174363830888690361922892394311692523055789890959981546668773505 (-735618750875205328747839/193362500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3302988681940936579890621212289273714528416889057664182980977904327403575800830871705772044568160072932902859342578346935583777535143006109350872196095497082494631914658776995011849841972490824521692970277672944721266852193666534585849555819765891 (-1471207849980536981461017/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303154079955190015355396979447479852227946608087193283921362591449556295521868619463105323568493176030535960210718565357642665735949031204601925121578904732242574899291731238736220439029088410065379610202144237340862588074341890015618381226303748 (-1471281549571732876440339/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295518682490914574825919846226809686561474355865402759864260944518888694897867442321200638686765446549019226232088255768316594487939830459548856102475329399883407927906111455055539402440115872595984873406673992852879326484344286265644098420334853 (-1467880622254430309618517/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302961775460822626475438413883176198466157732958188831295404809019140313565068447666633383207625255925814018823136339755397805478943341455967351842478271514531487147752605494789367000326842821754720246206357646891068600953524652329402237804470533 (-1471195909837437310771017/386725000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3302807082735366028370184609380700303629209068686569443991041932241950105848269319846382971318532825403499845130993114750606104067804285672814350848703571403437152421005892482981436751335359193404779974925616801785111210699533889371339688488329473 (-1471126989707108548917351/386725000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302291926526563601326920837865432832043496075831920526461331316053597345711574171446944354161886657717006423670403728755455719884074883240757141937762577608670283911865667070422912412825980573977376979583895604051798274603356623166688927000944897 (-1470897549329036807875827/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301161046906905907240199321879553654154158767129852060847926094577245917087562568439906196446266017256893381885838128123460335739514060284399057032890036740282707466038685408829563764532076904585535108346432146474969200574102065823103490381963521 (-1470393820368222110114661/386725000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302433699974056687530662923102242315449562853611865857922925625929064824674095777172715628395784571143884356108434516600415691277773437012867080753013878296894054503098851613710725590270714621042663299853616956016476505537456144781396473261846656 (-1470960672004692516693327/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301994496617153417424368494203495690385118977445458123189149264033040283656939166345274504601692155593061106050440728770631111944115135658507559156960268949792326665781082819059947034295716042461660825235475496291138635187853516679368202511032448 (-1470765036397256746873137/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3303122563168222186698007078537040838274093629933839972206236097227005419535031734131514949743892394516667464228609066399465942905921415678181813577206722575624324495964717977093334901721580778273349053807479072185532202419388502213670074628423808 (-735633739946775098271399/193362500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3289265647768756518748962433100544298530482750801755636826810866719834752882192580261061826879914144566622889761088268657080423594682001156865509607331207412465097080738040579781786071649402895206761720615038628029923985398573122114583591558963464 (-732547711676121021235149/193362500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301657527465910518153895154036659155001145625622528185978872871670192436641436913791495659141705292472721577240597153605487282328631306323076531871578941543678223539414848212875255574940847227707999143373960234830107629633671686728510227601023240 (-1470614928017975576265447/386725000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3301489108007617136444298711889597239923510684070981714029031269718039015592907025851131059614585274811876270350183552335373852668685327390679058424051681026503405471015004506692172089464599928691478864179423926400829989326752895440796693193334914 (-91908745329033280962843/24170312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301049279524360856368356725044597174860380989826664320304882275051484839446858640953561879998107472297211590810924667209757758803323966219076824873126895542570417976939537157410352116809942247298278829558364748982944946743523608848940049633292418 (-1470344030003762629927947/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291566711827521339486098880971849779297496695299457706725593573242492670030973573220207869935542063991156877391364269353758104943133541508928214782516149543406904434586603020894305156631383034240384030753914294094124812679189147002515461262327938 (-1466120332927379113687947/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298784993732702081377484094059671774804470270930468287973945247645745652349403613954686320919382341644319224328768122925421712925794500705159026873701145129332309056246989072735018628705819477089018256463984764890263486842575619540426290606391426 (-1469335477954274629447947/386725000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (499/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤118) (j : Fin n) :
    Fin 118 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough118 : ∀ j : Fin 54,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h118 : j.val<118
  · let offset : Fin 54 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough118 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 118 11 1 :=
  .leaf (decodeClippedLeaf 16 3303055179756745709211173756517390712142797432781601258046646154799017056024379462134446098006707972975200839029820568819768207353829661561823037873192549877313244069269880392345781158174363830888690361922892394311692523055789890959981546668773505 (-735618750875205328747839/193362500000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 118 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3302988681940936579890621212289273714528416889057664182980977904327403575800830871705772044568160072932902859342578346935583777535143006109350872196095497082494631914658776995011849841972490824521692970277672944721266852193666534585849555819765891 (-1471207849980536981461017/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303154079955190015355396979447479852227946608087193283921362591449556295521868619463105323568493176030535960210718565357642665735949031204601925121578904732242574899291731238736220439029088410065379610202144237340862588074341890015618381226303748 (-1471281549571732876440339/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295518682490914574825919846226809686561474355865402759864260944518888694897867442321200638686765446549019226232088255768316594487939830459548856102475329399883407927906111455055539402440115872595984873406673992852879326484344286265644098420334853 (-1467880622254430309618517/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3302961775460822626475438413883176198466157732958188831295404809019140313565068447666633383207625255925814018823136339755397805478943341455967351842478271514531487147752605494789367000326842821754720246206357646891068600953524652329402237804470533 (-1471195909837437310771017/386725000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 118 11 1 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 118 11 1 :=
  .leaf (decodeClippedLeaf 16 3302807082735366028370184609380700303629209068686569443991041932241950105848269319846382971318532825403499845130993114750606104067804285672814350848703571403437152421005892482981436751335359193404779974925616801785111210699533889371339688488329473 (-1471126989707108548917351/386725000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 118 11 1 :=
  .split 1 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 118 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3302291926526563601326920837865432832043496075831920526461331316053597345711574171446944354161886657717006423670403728755455719884074883240757141937762577608670283911865667070422912412825980573977376979583895604051798274603356623166688927000944897 (-1470897549329036807875827/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301161046906905907240199321879553654154158767129852060847926094577245917087562568439906196446266017256893381885838128123460335739514060284399057032890036740282707466038685408829563764532076904585535108346432146474969200574102065823103490381963521 (-1470393820368222110114661/386725000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 118 11 1 :=
  .split 2 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 118 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302433699974056687530662923102242315449562853611865857922925625929064824674095777172715628395784571143884356108434516600415691277773437012867080753013878296894054503098851613710725590270714621042663299853616956016476505537456144781396473261846656 (-1470960672004692516693327/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301994496617153417424368494203495690385118977445458123189149264033040283656939166345274504601692155593061106050440728770631111944115135658507559156960268949792326665781082819059947034295716042461660825235475496291138635187853516679368202511032448 (-1470765036397256746873137/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3303122563168222186698007078537040838274093629933839972206236097227005419535031734131514949743892394516667464228609066399465942905921415678181813577206722575624324495964717977093334901721580778273349053807479072185532202419388502213670074628423808 (-735633739946775098271399/193362500000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 118 11 1 :=
  .split 0 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 118 11 1 :=
  .leaf (decodeClippedLeaf 16 3289265647768756518748962433100544298530482750801755636826810866719834752882192580261061826879914144566622889761088268657080423594682001156865509607331207412465097080738040579781786071649402895206761720615038628029923985398573122114583591558963464 (-732547711676121021235149/193362500000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 118 11 1 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 118 11 1 :=
  .leaf (decodeClippedLeaf 16 3301657527465910518153895154036659155001145625622528185978872871670192436641436913791495659141705292472721577240597153605487282328631306323076531871578941543678223539414848212875255574940847227707999143373960234830107629633671686728510227601023240 (-1470614928017975576265447/386725000000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 118 11 1 :=
  .split 2 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 118 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3301489108007617136444298711889597239923510684070981714029031269718039015592907025851131059614585274811876270350183552335373852668685327390679058424051681026503405471015004506692172089464599928691478864179423926400829989326752895440796693193334914 (-91908745329033280962843/24170312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301049279524360856368356725044597174860380989826664320304882275051484839446858640953561879998107472297211590810924667209757758803323966219076824873126895542570417976939537157410352116809942247298278829558364748982944946743523608848940049633292418 (-1470344030003762629927947/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3291566711827521339486098880971849779297496695299457706725593573242492670030973573220207869935542063991156877391364269353758104943133541508928214782516149543406904434586603020894305156631383034240384030753914294094124812679189147002515461262327938 (-1466120332927379113687947/386725000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298784993732702081377484094059671774804470270930468287973945247645745652349403613954686320919382341644319224328768122925421712925794500705159026873701145129332309056246989072735018628705819477089018256463984764890263486842575619540426290606391426 (-1469335477954274629447947/386725000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 118 11 1 :=
  .split 0 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree14_packet0 from rfl]
  exact packedTree14OK_packet0

private theorem numeric310Signed330BoxG16S3Grouped4Support16 (p : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(499/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (499/160:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG16S3Grouped4Support16 (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18498477861/7734500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((1754323661/1546900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(6244427795853/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)=(6244427795853/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(2844557825381/2000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)+(((1733933535199/10000000000000:ℚ):ℚ):ℝ)=(2844557825381/2000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (499/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6244427795853/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(499/160:ℚ)) ⟨6244427795853, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2844557825381/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(499/160:ℚ)) ⟨2844557825381, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S3Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP251D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114883984392, 10114883984395), (10230185370998, 10230185371001), (10345902448039, 10345902448042),
  (10462033523797, 10462033523800), (10578576926225, 10578576926228), (10695531002572, 10695531002575), (10812894119018, 10812894119021),
  (10930664660319, 10930664660322), (11048841029462, 11048841029465), (11167421647322, 11167421647325), (11286404952338, 11286404952341),
  (11405789400193, 11405789400196), (11525573463497, 11525573463500), (11645755631488, 11645755631491), (11766334409730, 11766334409733),
  (11887308319827, 11887308319830), (12008675899138, 12008675899141), (12130435700504, 12130435700507), (12252586291977, 12252586291980),
  (12375126256557, 12375126256560), (12498054191940, 12498054191943), (12621368710262, 12621368710265), (12745068437859, 12745068437862),
  (12869152015026, 12869152015029), (12993618095787, 12993618095790), (13118465347665, 13118465347668), (13243692451460, 13243692451463),
  (13369298101033, 13369298101036), (13495281003092, 13495281003095), (13621639876986, 13621639876989), (13748373454501, 13748373454504),
  (13875480479663, 13875480479666), (14002959708542, 14002959708545), (14130809909064, 14130809909067), (14259029860824, 14259029860827),
  (14387618354906, 14387618354909), (14516574193705, 14516574193708), (14645896190752, 14645896190755), (14775583170545, 14775583170548),
  (14905633968381, 14905633968384), (15036047430196, 15036047430199), (15166822412403, 15166822412406), (15297957781735, 15297957781738),
  (15429452415095, 15429452415098), (15561305199402, 15561305199405), (15693515031449, 15693515031452), (15826080817755, 15826080817758),
  (15959001474425, 15959001474428), (16092275927015, 16092275927018), (16225903110392, 16225903110395), (16359881968605, 16359881968608),
  (16494211454751, 16494211454754), (16628890530854, 16628890530857), (16763918167731, 16763918167734), (16899293344879, 16899293344882),
  (17035015050348, 17035015050351), (17171082280625, 17171082280628), (17307494040521, 17307494040524), (17444249343051, 17444249343054),
  (17581347209332, 17581347209335), (17718786668465, 17718786668468), (17856566757433, 17856566757436), (17994686520996, 17994686520999),
  (18133145011583, 18133145011586), (18271941289197, 18271941289200), (18411074421310, 18411074421313), (18550543482770, 18550543482773),
  (18690347555702, 18690347555705), (18830485729415, 18830485729418), (18970957100309, 18970957100312), (19111760771784, 19111760771787),
  (19252895854154, 19252895854157), (19394361464554, 19394361464557), (19536156726859, 19536156726862), (19678280771595, 19678280771598),
  (19820732735859, 19820732735862), (19963511763237, 19963511763240), (20106617003723, 20106617003726), (20250047613640, 20250047613643),
  (20393802755563, 20393802755566), (20537881598243, 20537881598246), (20682283316530, 20682283316533), (20827007091304, 20827007091307),
  (20972052109397, 20972052109400), (21117417563526, 21117417563529), (21263102652221, 21263102652224), (21409106579757, 21409106579760),
  (21555428556084, 21555428556087), (21702067796766, 21702067796769), (21849023522907, 21849023522910), (21996294961095, 21996294961098),
  (22143881343333, 22143881343336), (22291781906979, 22291781906982), (22439995894684, 22439995894687), (22588522554330, 22588522554333),
  (22737361138974, 22737361138977), (22886510906787, 22886510906790), (23035971120996, 23035971120999), (23185741049830, 23185741049833),
  (23335819966460, 23335819966463), (23486207148948, 23486207148951), (23636901880191, 23636901880194), (23787903447866, 23787903447869),
  (23939211144384, 23939211144387), (24090824266829, 24090824266832), (24242742116914, 24242742116917), (24394964000930, 24394964000933),
  (24547489229692, 24547489229695), (24700317118498, 24700317118501), (24853446987074, 24853446987077), (25006878159531, 25006878159534),
  (25160609964316, 25160609964319), (25314641734168, 25314641734171), (25468972806074, 25468972806077), (25623602521220, 25623602521223),
  (25778530224952, 25778530224955), (25933755266730, 25933755266733), (26089277000086, 26089277000089), (26245094782583, 26245094782586),
  (26401207975772, 26401207975775), (26557615945153, 26557615945156), (26714318060134, 26714318060137), (26871313693990, 26871313693993),
  (27028602223826, 27028602223829), (27186183030540, 27186183030543), (27344055498778, 27344055498781), (27502219016907, 27502219016910),
  (27660672976967, 27660672976970)
]

private def supportGrid310SharedP251D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP251D80N128[i.val]!⟩

private theorem supportGridValid310SharedP251D80N128 : supportGrid310SharedP251D80N128.Valid (251/171:ℚ) (251/171:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[872060482439799221903647246367921383272236739682076418643740760043785365268380155909611846907213788481230408142720403189992090763351394862094467330187254191003991207066075483472198986029774234682808680538126439287698112221409664670524800336068917628461135066321591643738518967637446071382312880233828083292402582315919462219328130192861677258635106592084464205462161021151274441713719764059884111336479716604637076,
  858783021038069095415946412271268325279093113224857484175950410726528923736095560092290856074494982070200324827925176869887140789976054422763006604601787511414694394984212771891681303910390349896975753436097538055598315414119282651825166370575669591149010625432834763256930526491367075981284235987455098089803384593293129188610116516726290102543646870169542108113498382583080288787747271512432821057616363682119327,
  364587243164208134730208006352010562799545936213157902706903180298704119520593596094668238672646431976326862428231535805246446933436440590100810217800212001739927478341120863113265662801361241854993302961408059519966216650195286879343852133664835918634678158507125322870247738258312158611651162163016349531673557861513177745160236435455823303146972091954844669361698875324224116526537474124723849480241116281480913,
  966828014881060517743203710773321060784823079636362829933523609465678001991107366224306461713225864676916496428842265721320691955496516669617448135082079552936383720600322806717608006858703503921619684071959962690666076996782315009880970096395746456735957991830354392762871752439247078518353544570497587012687710081835379531983659973449521860161488812619596829099070009136307398353467117956196607848297112766158874,
  965909695031610647482095061338345955902942098871264405815670885576176417667789058191027493449537708308792584998474263514663461496860509983101431189434225798694768251361542507174906079173362194732061509991347006069888922829241831322760842472894884123808531257160859732759619861441445889681717264141652143345352738896750906492111169149413857294552736955856704665733584571120361551229945319413312812759363558272594241,
  890945211099101431717219378817435018729810713273658982301918489367347365109008508683935966673246660682883232968433006969116209866665548169709821196154255561038819789098635030427340393134109885785568061230275436831399740092357034691984323671269186201226038161700784285988471461539218166729937719019709623670378365952858595167861764208071305357408572577996024385033165798051296311723436285046498643765463289609777538,
  1009383005872436651413328730247840230597772971909500450537471094336912231197089040396175537601698124900079324377140454757848555632275147020372241673252384801929582695675165165649105566652920581039064857371534460655207635261529761215469548432145767115604151955600183533715455842326744260430970625652709430880106824206700029583622907396647659157298487722365840436221504792159562610572987828770011538919342076149083224]

private def model_packet1 : ClippedChartReplay 128 112 11 1 where
  core := ⟨⟨(589305113/517700000:ℚ),(6161053713/2588500000:ℚ),(877/1250:ℚ),(2477779994169/10000000000000:ℚ),(862511342611/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP251D80N128 (by decide) (251/171:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000613/2000000000000:ℚ),(86691/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(379623/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996338362323/10000000000000:ℚ),(336277/50000000:ℚ),(86681/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000613/2000000000000:ℚ),(379623/100000000:ℚ),(86691/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9992677632563/10000000000000:ℚ),(168119/25000000:ℚ),(168119/25000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999267671863/2000000000000:ℚ),(336277/50000000:ℚ),(379579/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999267671863/2000000000000:ℚ),(379579/100000000:ℚ),(336277/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9968074737053/10000000000000:ℚ),(733411/25000000:ℚ),(379239/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(379623/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968074736841/10000000000000:ℚ),(165497/10000000:ℚ),(733411/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011841/10000000000000:ℚ),(1656633/100000000:ℚ),(1656633/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(339335503/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(339335503/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(339335503/2000000000000:ℚ)⟩],![⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(339335503/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(339335503/2000000000000:ℚ),(339335503/2000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩],![⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(23785893/16000000000:ℚ),(23785893/16000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩,⟨(65128287143/5000000000000:ℚ),(65128287143/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 112 11 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3325155610327378810714628549430308467589924709654769322537872731382319588605191959105098597850961107680311613673629031239022353065500117964918163751396930838700750534917871214866720797163885483168781363737157030357375725075660262531812271636549761 (-9913450536537591277884393/2588500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3325011987547758134240076682292801268296660862355566452175527224249264011375158370045066837993426903712107763534773258775846879676305618484702630622506160466680193772032838417893731483595814926845545755076226867993305977743582035476697013334802563 (-1982604496880329510080327/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3325170509172127343246859961280994542895084270829590739317822178826194363052147637373640486475589057491973730492742185821776361678499834477587293775070629244615984530049842069351946440161077703616347334147138298890766150232321326980586456829784324 (-9913495068788029044202647/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317817538584788810176777109665062477084544663945446228646430756768922470030405083441056176005690515020531160347272463575804160101796360625695499784494995457071222679456906637550516420445013334180564273330304338350953611233579157152542115265114373 (-494578657505411574293601/129425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325043842944834023648454909873436890167626068276249116934963423967103935378302102063438606268096070483737808529924770824663540614831127759774260314837990381534625180270101759176800414093095318914212611760330233359603483901938706525551556189614341 (-991311745968571053664077/258850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3324815697872890156201473542696815757767863793563212130747249631936124537487268035836655662379662211418768941882124918145735222108841990675860557374049428028145313175829887144811573499038898652216074873642598483644692575388462100141214286818963713 (-1982487456837839169644769/517700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324325103920377612280219384030747412256162337873047723051583244615332146089680535564189332833185692839819736371978337990534598503286315282793595114912394452480180106358569900952366758892633130043347156599082415145929738930899996801725484381368577 (-1982194925526783528254769/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323370119228318770134400733047108940496133590723665400504348862527272040022301877845202979113732635039891373349089689623948831528904565160299296552223315755752723002203350215364484004052892027552114979471730307120043327565188665467894930448707841 (-9908127508812835496841087/2588500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324494044317298145509683787456013476917761887544717896871616133285503120562711421248495672534649934073354064272052621948811026971643243661297767023923632777391708987029179488069003854508041104151801889808204675322254144794976089733549852257263744 (-4955739252986447528753733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324187732404288040836236610669052800430730391880575648655523126664325854601752878755334567544783660565531461195867052121261647409250532677501809600690695197978679683112119053747363094976260986828954168145059227341769147516155937636502904256045184 (-9910565237185015731998553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325211949839950462833780392397356370641277676372654087890647254079431393285299777114108704053338569648616467683266321656474918866628031194131990854234868438017647086542270048846349055696959522488622710303772007779150418314146766992826629985370240 (-4956809249500899385342413/1294250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313519378156444540143688012903043098013551583590931600597360008674720402331885348131168400836716848492130827799494648453087810039121264141038558931920426068116487762646139350100119152029238069437098420224786152791354556599705919055519798729240840 (-9878759111630247981206217/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324840650833150933370976349565997049065942803156357093273189741342838881358239592316583722796879920732544038212504391664763935406365287069448559642421252197406428190820771385744022805683954078945487872417991628185714405838977608152393479081554184 (-9912511570473401224406217/2588500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323474906033253857794954688943595287139566837827658387735804068911008433116794489575218762847376361449931450780845475369910696651404287535045426903666176613657577822472161756655657033659496162907239082065931853395555828845914580612340155060707458 (-9908439723168484227478857/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323078836394713301272554128656729768568699280885799947068582155305595539927250671940962558506377080280380815619748801555147429554394280554368837590249622937289788723325247552063424911871633996406100251772738403169180741761928906976021945918488706 (-4953629518853430284729913/1294250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313446238373133749126285100652864737711275851325964544463686802960694743500677184929293012834105370937263810096728605166788209280398619501738055175374798735477837301657656093519559086374151807861878762487715119918261630468678504113243490736439426 (-9878541094112636958281217/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320587499502228911129685936559884981390229820596480125984180990763840430730094949301410588373107120594572935428559994774321810457249799915770750529809186406341153577151380292120668944936620411978003375549355127919337406886809373901797735896924290 (-9899831674978415154131217/2588500000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (501/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤112) (j : Fin n) :
    Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem supportThrough112 : ∀ j : Fin 48,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP251D80N128 (251/171:ℚ) := by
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
  by_cases h112 : j.val<112
  · let offset : Fin 48 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough112 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 112 11 1 :=
  .leaf (decodeClippedLeaf 16 3325155610327378810714628549430308467589924709654769322537872731382319588605191959105098597850961107680311613673629031239022353065500117964918163751396930838700750534917871214866720797163885483168781363737157030357375725075660262531812271636549761 (-9913450536537591277884393/2588500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 112 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3325011987547758134240076682292801268296660862355566452175527224249264011375158370045066837993426903712107763534773258775846879676305618484702630622506160466680193772032838417893731483595814926845545755076226867993305977743582035476697013334802563 (-1982604496880329510080327/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3325170509172127343246859961280994542895084270829590739317822178826194363052147637373640486475589057491973730492742185821776361678499834477587293775070629244615984530049842069351946440161077703616347334147138298890766150232321326980586456829784324 (-9913495068788029044202647/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317817538584788810176777109665062477084544663945446228646430756768922470030405083441056176005690515020531160347272463575804160101796360625695499784494995457071222679456906637550516420445013334180564273330304338350953611233579157152542115265114373 (-494578657505411574293601/129425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325043842944834023648454909873436890167626068276249116934963423967103935378302102063438606268096070483737808529924770824663540614831127759774260314837990381534625180270101759176800414093095318914212611760330233359603483901938706525551556189614341 (-991311745968571053664077/258850000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 112 11 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 112 11 1 :=
  .leaf (decodeClippedLeaf 16 3324815697872890156201473542696815757767863793563212130747249631936124537487268035836655662379662211418768941882124918145735222108841990675860557374049428028145313175829887144811573499038898652216074873642598483644692575388462100141214286818963713 (-1982487456837839169644769/517700000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 112 11 1 :=
  .split 1 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 112 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3324325103920377612280219384030747412256162337873047723051583244615332146089680535564189332833185692839819736371978337990534598503286315282793595114912394452480180106358569900952366758892633130043347156599082415145929738930899996801725484381368577 (-1982194925526783528254769/517700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323370119228318770134400733047108940496133590723665400504348862527272040022301877845202979113732635039891373349089689623948831528904565160299296552223315755752723002203350215364484004052892027552114979471730307120043327565188665467894930448707841 (-9908127508812835496841087/2588500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 112 11 1 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 112 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324494044317298145509683787456013476917761887544717896871616133285503120562711421248495672534649934073354064272052621948811026971643243661297767023923632777391708987029179488069003854508041104151801889808204675322254144794976089733549852257263744 (-4955739252986447528753733/1294250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324187732404288040836236610669052800430730391880575648655523126664325854601752878755334567544783660565531461195867052121261647409250532677501809600690695197978679683112119053747363094976260986828954168145059227341769147516155937636502904256045184 (-9910565237185015731998553/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325211949839950462833780392397356370641277676372654087890647254079431393285299777114108704053338569648616467683266321656474918866628031194131990854234868438017647086542270048846349055696959522488622710303772007779150418314146766992826629985370240 (-4956809249500899385342413/1294250000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 112 11 1 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 112 11 1 :=
  .leaf (decodeClippedLeaf 16 3313519378156444540143688012903043098013551583590931600597360008674720402331885348131168400836716848492130827799494648453087810039121264141038558931920426068116487762646139350100119152029238069437098420224786152791354556599705919055519798729240840 (-9878759111630247981206217/2588500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 112 11 1 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 112 11 1 :=
  .leaf (decodeClippedLeaf 16 3324840650833150933370976349565997049065942803156357093273189741342838881358239592316583722796879920732544038212504391664763935406365287069448559642421252197406428190820771385744022805683954078945487872417991628185714405838977608152393479081554184 (-9912511570473401224406217/2588500000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 112 11 1 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 112 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323474906033253857794954688943595287139566837827658387735804068911008433116794489575218762847376361449931450780845475369910696651404287535045426903666176613657577822472161756655657033659496162907239082065931853395555828845914580612340155060707458 (-9908439723168484227478857/2588500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323078836394713301272554128656729768568699280885799947068582155305595539927250671940962558506377080280380815619748801555147429554394280554368837590249622937289788723325247552063424911871633996406100251772738403169180741761928906976021945918488706 (-4953629518853430284729913/1294250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313446238373133749126285100652864737711275851325964544463686802960694743500677184929293012834105370937263810096728605166788209280398619501738055175374798735477837301657656093519559086374151807861878762487715119918261630468678504113243490736439426 (-9878541094112636958281217/2588500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320587499502228911129685936559884981390229820596480125984180990763840430730094949301410588373107120594572935428559994774321810457249799915770750529809186406341153577151380292120668944936620411978003375549355127919337406886809373901797735896924290 (-9899831674978415154131217/2588500000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 112 11 1 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree14_packet1 from rfl]
  exact packedTree14OK_packet1

private theorem numeric310Signed330BoxG16S5Grouped4Support16 (p : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(501/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (501/160:ℚ) (251/80:ℚ) (251/171:ℚ) supportGrid310SharedP251D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP251D80N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG16S5Grouped4Support16 (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6161053713/2588500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((589305113/517700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12477779994169/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)=(12477779994169/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(14202802679391/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2477779994169/10000000000000:ℚ):ℚ):ℝ)+(((862511342611/5000000000000:ℚ):ℚ):ℝ)=(14202802679391/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (501/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12477779994169/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(501/160:ℚ)) ⟨12477779994169, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14202802679391/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(501/160:ℚ)) ⟨14202802679391, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S5Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP253D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114458259936, 10114458259939), (10229327559133, 10229327559136), (10344606194813, 10344606194816),
  (10460292484219, 10460292484222), (10576384764231, 10576384764234), (10692881390989, 10692881390992), (10809780739530, 10809780739533),
  (10927081203429, 10927081203432), (11044781194456, 11044781194459), (11162879142236, 11162879142239), (11281373493919, 11281373493922),
  (11400262713863, 11400262713866), (11519545283320, 11519545283323), (11639219700130, 11639219700133), (11759284478427, 11759284478430),
  (11879738148344, 11879738148347), (12000579255740, 12000579255743), (12121806361913, 12121806361916), (12243418043341, 12243418043344),
  (12365412891412, 12365412891415), (12487789512175, 12487789512178), (12610546526083, 12610546526086), (12733682567754, 12733682567757),
  (12857196285730, 12857196285733), (12981086342245, 12981086342248), (13105351412999, 13105351413002), (13229990186931, 13229990186934),
  (13355001366009, 13355001366012), (13480383665011, 13480383665014), (13606135811323, 13606135811326), (13732256544731, 13732256544734),
  (13858744617229, 13858744617232), (13985598792819, 13985598792822), (14112817847325, 14112817847328), (14240400568207, 14240400568210),
  (14368345754380, 14368345754383), (14496652216033, 14496652216036), (14625318774463, 14625318774466), (14754344261894, 14754344261897),
  (14883727521323, 14883727521326), (15013467406346, 15013467406349), (15143562781007, 15143562781010), (15274012519636, 15274012519639),
  (15404815506700, 15404815506703), (15535970636652, 15535970636655), (15667476813782, 15667476813785), (15799332952077, 15799332952080),
  (15931537975079, 15931537975082), (16064090815746, 16064090815749), (16196990416318, 16196990416321), (16330235728182, 16330235728185),
  (16463825711748, 16463825711751), (16597759336314, 16597759336317), (16732035579948, 16732035579951), (16866653429360, 16866653429363),
  (17001611879787, 17001611879790), (17136909934870, 17136909934873), (17272546606545, 17272546606548), (17408520914923, 17408520914926),
  (17544831888184, 17544831888187), (17681478562465, 17681478562468), (17818459981754, 17818459981757), (17955775197787, 17955775197790),
  (18093423269939, 18093423269942), (18231403265132, 18231403265135), (18369714257726, 18369714257729), (18508355329428, 18508355329431),
  (18647325569196, 18647325569199), (18786624073141, 18786624073144), (18926249944437, 18926249944440), (19066202293233, 19066202293236),
  (19206480236560, 19206480236563), (19347082898245, 19347082898248), (19488009408825, 19488009408828), (19629258905463, 19629258905466),
  (19770830531867, 19770830531870), (19912723438202, 19912723438205), (20054936781019, 20054936781022), (20197469723167, 20197469723170),
  (20340321433725, 20340321433728), (20483491087918, 20483491087921), (20626977867046, 20626977867049), (20770780958411, 20770780958414),
  (20914899555243, 20914899555246), (21059332856630, 21059332856633), (21204080067448, 21204080067451), (21349140398292, 21349140398295),
  (21494513065407, 21494513065410), (21640197290626, 21640197290629), (21786192301301, 21786192301304), (21932497330237, 21932497330240),
  (22079111615633, 22079111615636), (22226034401019, 22226034401022), (22373264935192, 22373264935195), (22520802472157, 22520802472160),
  (22668646271068, 22668646271071), (22816795596172, 22816795596175), (22965249716745, 22965249716748), (23114007907044, 23114007907047),
  (23263069446244, 23263069446247), (23412433618386, 23412433618389), (23562099712324, 23562099712327), (23712067021671, 23712067021674),
  (23862334844747, 23862334844750), (24012902484525, 24012902484528), (24163769248585, 24163769248588), (24314934449058, 24314934449061),
  (24466397402584, 24466397402587), (24618157430257, 24618157430260), (24770213857581, 24770213857584), (24922566014420, 24922566014423),
  (25075213234955, 25075213234958), (25228154857637, 25228154857640), (25381390225142, 25381390225145), (25534918684324, 25534918684327),
  (25688739586176, 25688739586179), (25842852285785, 25842852285788), (25997256142286, 25997256142289), (26151950518828, 26151950518831),
  (26306934782524, 26306934782527), (26462208304417, 26462208304420), (26617770459437, 26617770459440), (26773620626362, 26773620626365),
  (26929758187777, 26929758187780), (27086182530041, 27086182530044), (27242893043243, 27242893043246), (27399889121169, 27399889121172),
  (27557170161263, 27557170161266)
]

private def supportGrid310SharedP253D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP253D80N128[i.val]!⟩

private theorem supportGridValid310SharedP253D80N128 : supportGrid310SharedP253D80N128.Valid (253/173:ℚ) (253/173:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[871370274183018395716354287777849614849463893756970538617956401038118104889797544996826195091478111532987883398149257083932688778174787605490171890060383295605783524029989799561468086192358876569841804921973310568715854888423039619276564156271419309009048131407191855612825389567213558720819903410840213217001908310990384056951271169741944602354738840031952209469359592058065520884165351103850383657149100597036380,
  915893928189905732595871028905689174546965505774225233434107203632748605537766062566678862285961923982954232976092922474107832135925428706683041939377992701868273614125360134135444956673587120275211487721671237580251606611041303069531991349415001903746663615940996254286588165431139358344834043663633267855755075650722077127272699225919125422695104859543465716070066541145133651559592380075563197100115583227343022,
  964777688960980441225336883395215949756768075144969191535627644740053194055255733686960074541981475270523871869605829807644668821633671109833016779902338025598168863354126551419866463350639915069083140625133925944844776637267213717510254137004066834249488006965530463112119053764771447083732106237941590932873687629756404478248927792111034379278318739281832669742328598035993094000812868862830023521387294259063517,
  857214795881389943684150155231115440684488630611224165099826061829560434856693044449805946772514451548455636403071667360551022911536713124245255303581774817530456030612748543466040965443871032016748516578196245750007866503994890304219802447266941930588341220125119860841503346357642181955007708590565924144963501113477579548481651925375176149777613517046876163368016013807122395240117428320890315786033488562183394,
  929857930017953341723214666279782958679913627781422669427597374840527154715215380718038418525987514591170226589224311158584151570133907940187605641271473061827680649513153789839310939066781587326027919959291643705885620920201274302883917404896216519212192634792583130620832904142721593641051887668206330427341163947898743520616095799575199998937185925221040450954406465139386229451115955565399338149142993914294400,
  1006259162503043484711434722386588641574371409981622619091912348388304251937495282802133800990901867275664156589352956424561589811431009708653462471115728643142945861600303903043177695190482144446944514959859256134251726019196148372621448699355748243304083596016616288294400047997997821232197167343626844516245371140645733006525139249251364451276884449626043488429174783382395256232556149347043606406757198075125418,
  999266115150026944413336234339936440414182280543366778737202359205934121662022717875875486334117051998503763403339485259872872379498845204258778384150184267041265946480475579289177100687019683423687777243468823946285203189646584838981724217656223695607537957426214194718562874052968960303449731344043434130511476986545884833613628591786800861287901690580965859009798526501229810024799989997036800465379873253231725,
  167352695075015146918950172995938006781480804529038103351447530635670779682070094291905780379698299064816129965075880942192100775243182079361168466781417231981744575624720536541446726771571992365631893130161600180501435799400778486825990986728634842311635548048711652886594277813685661219590673849015845597398278584377002958980540174890496239269209598222927745458]

private def model_packet2 : ClippedChartReplay 128 126 12 1 where
  core := ⟨⟨(359019739/313100000:ℚ),(3690505539/1565500000:ℚ),(877/1250:ℚ),(153495053709/625000000000:ℚ),(1707466409533/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP253D80N128 (by decide) (253/173:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40123/50000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178773/50000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998266874311/5000000000000:ℚ),(317423/50000000:ℚ),(357507/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996533747709/10000000000000:ℚ),(317423/50000000:ℚ),(80237/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178773/50000000:ℚ),(40123/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1249133538109/1250000000000:ℚ),(634777/100000000:ℚ),(634777/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(40123/50000000:ℚ),(40123/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998266874311/5000000000000:ℚ),(357507/100000000:ℚ),(317423/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969245146363/10000000000000:ℚ),(1408967/50000000:ℚ),(178601/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(178773/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993849030861/2000000000000:ℚ),(79311/5000000:ℚ),(1408967/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(79387/5000000:ℚ),(79387/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩],![⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩],![⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(1583056097/10000000000000:ℚ),(1583056097/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩],![⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(14113093819/10000000000000:ℚ),(14113093819/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩,⟨(1965930581/156250000000:ℚ),(1965930581/156250000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 126 12 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3368647213527209973356416652825236859790837776650048878237931638042989853064844677232610260461818830426339434841725105197553923397021877133567474629218956677589056992953545068153249315304287689658134799932212727648700709905761322761176322280673409 (-3036989707755481304587299/782750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3368690842137269273132290855255265195150385346428571974719069683795386052286774210128032717775159265224730734188755685046405432099927995861164640060266553507621865580007530372156015968893650981581433873119607237155390317087294734246465071548649730 (-3037029005315257395412299/782750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3368613873455045752328198491528693763204969395627792605364170093614797918055200040869911334487427450183286416770817581492058512958674768325516664633906051644107287491627061507939123029297120958199069045285298296989561813022822990001682897535828099 (-607391913318713522003529/156550000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368142345856301821685491438191136192285878688964141048361998367747114259541229431234911023604239984538635471733292225508951557670324201672455039222425957175695395330474183144942253728089301572144004264590844487183084127177655901220302436979888389 (-607306906926626703863529/156550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368575193761948833586320146918722212360678301315656645722343006345219070185651033724932224007153443078319503745635084381963349781931612999233613252602711796378648891080128293370682799495921407570436424074902315216766897633746730900572040225018117 (-6073849416458024247631281/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368396642047349956960622554319331949657552683494681822553676199206411299995263051713933713117841829511717391921619101694405155790565198196282707510560845057655148301198287535760166614919333744821524290773379818264580588044833535638679622460821765 (-759190944101436262283841/195687500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3360798231225632233791266350290646461226350331050779098516088193592467942159091818007884021866723151225186693357126055542114998735765485380374680525470895156638333052110940069839198406365339338578486430172894909863621474605310064941059674028560642 (-3029913531884374915352967/782750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3368488431433527047795185312367370602503697019703417868624207462590794915700044722913458926094548973642859701504153861692074234393637407782820865768268082920958417700734378062195809359565816507623270500919369504534212613680061952586317103681425665 (-1214738647907179084083627/313100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368074389412335410250935648507235596771184370164198201561523348036988887318349686053446707473252852183265675824111923691428659715066723361906387882456424745410914345666961663706889170612510188545392448027633969093222236253394439834040030710124801 (-1214589289638536277393627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367132662608348205869329111384026402446273622361874651874271736909453117284378810759923690816956673236615212457999372737259747614250531998995504298693199241856081797294328243134025737869259736400678943584565981608113392510101442570606459631620353 (-6071248486891937258624373/1565500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368255311397690212880664218827256661785773036952051498966059772210790959785535334169508736210903327747875794321534384676596840660898936643948557087820240207397661658788374965569666795864311203279295924738031388626828236082971598048071432696115328 (-1214654571133973262543627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367900109394482306100403933808201884109791943922729583035606013145308184039315919431146466040761280488735178608685650516874222605594305376249392365519944015358838710391881460177052344762643526322769523395166209041672082293233985935767528197140608 (-6072632215424069073224373/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3366781680208024104873846504073515035251093745689428420545279629240357406075469636037522181107216094814607810252077743502608542208488285640420807387924928394288966335754415876496946138393137777923649771995309966652248101257514619164661174106792064 (-3035307823067133926728119/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366511938186669125192130198989260528089825098657979946635455974067769023658382705196959156825201385351690263294877540388423617570429613119379749722352996727225754366251406200341044833083536463495045562097708647602335147305829737212010536588959872 (-6070129262738100868030611/1565500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3353619045764450668902068468719210363771408982495047810268780254632533455790704372556806664245600789456378792823648300730880330942536039060619139194107209587775446926482590445930815908240835074066185332119715628189391630311925995472481832045039881 (-6046882238632101142046793/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368568395512858831591337404869296770479637427396712055209504570968936150440620770430103975187048618962750208456325433364345846230332016066323414337611173803021304083137494636486389179895842811462571563676605964998282378981293180536122234075009289 (-3036918657036480785679747/782750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3367125395514494027683571386366206841636409538395895808084879286481788267947590077711770677101034319397632581854247582121942017286213473864660256826238371996176276159375500990898613670266883577759959480857683180344799821509173306190471139955339394 (-6071235386452898046746793/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366762822229706005124389434700110557456101369539697716527177389469521626248020085861409022477491529808980796579043878338759306732658570689439766267848217873983282482835581360326198477689238200312866400248552964273042078148271304268826158045032578 (-6070581589459081295903031/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355211450961202907544955044313173402756873025456939722752284140814237565297638863708832804025444017684190241279738078477656689984719269940175626447754799189845738905189780129739437225523084036622705077762773088457747649480420390435956743689609346 (-604975347219984639344439/156550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364056129308584016059984549568157831575781166590271941777342078694044418396667829925082545758556734078348355897743178349987314006106853780271994504000250776949528495901939542192598021024208768549068497754801328721647007875921593083419912945545346 (-6065701159467535968931689/1565500000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (101/32:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤126) (j : Fin n) :
    Fin 126 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem supportThrough126 : ∀ j : Fin 62,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP253D80N128 (253/173:ℚ) := by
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
  by_cases h126 : j.val<126
  · let offset : Fin 62 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough126 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3368647213527209973356416652825236859790837776650048878237931638042989853064844677232610260461818830426339434841725105197553923397021877133567474629218956677589056992953545068153249315304287689658134799932212727648700709905761322761176322280673409 (-3036989707755481304587299/782750000000000000000000:ℚ) true)

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3368690842137269273132290855255265195150385346428571974719069683795386052286774210128032717775159265224730734188755685046405432099927995861164640060266553507621865580007530372156015968893650981581433873119607237155390317087294734246465071548649730 (-3037029005315257395412299/782750000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 126 12 1 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3368613873455045752328198491528693763204969395627792605364170093614797918055200040869911334487427450183286416770817581492058512958674768325516664633906051644107287491627061507939123029297120958199069045285298296989561813022822990001682897535828099 (-607391913318713522003529/156550000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368142345856301821685491438191136192285878688964141048361998367747114259541229431234911023604239984538635471733292225508951557670324201672455039222425957175695395330474183144942253728089301572144004264590844487183084127177655901220302436979888389 (-607306906926626703863529/156550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3368575193761948833586320146918722212360678301315656645722343006345219070185651033724932224007153443078319503745635084381963349781931612999233613252602711796378648891080128293370682799495921407570436424074902315216766897633746730900572040225018117 (-6073849416458024247631281/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3368396642047349956960622554319331949657552683494681822553676199206411299995263051713933713117841829511717391921619101694405155790565198196282707510560845057655148301198287535760166614919333744821524290773379818264580588044833535638679622460821765 (-759190944101436262283841/195687500000000000000000:ℚ) true)))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3360798231225632233791266350290646461226350331050779098516088193592467942159091818007884021866723151225186693357126055542114998735765485380374680525470895156638333052110940069839198406365339338578486430172894909863621474605310064941059674028560642 (-3029913531884374915352967/782750000000000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 126 12 1 :=
  .split 1 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 126 12 1 :=
  .split 2 false packedTree1_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 126 12 1 :=
  .split 0 false packedTree0_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3368488431433527047795185312367370602503697019703417868624207462590794915700044722913458926094548973642859701504153861692074234393637407782820865768268082920958417700734378062195809359565816507623270500919369504534212613680061952586317103681425665 (-1214738647907179084083627/313100000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 126 12 1 :=
  .split 1 false packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 126 12 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3368074389412335410250935648507235596771184370164198201561523348036988887318349686053446707473252852183265675824111923691428659715066723361906387882456424745410914345666961663706889170612510188545392448027633969093222236253394439834040030710124801 (-1214589289638536277393627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367132662608348205869329111384026402446273622361874651874271736909453117284378810759923690816956673236615212457999372737259747614250531998995504298693199241856081797294328243134025737869259736400678943584565981608113392510101442570606459631620353 (-6071248486891937258624373/1565500000000000000000000:ℚ) true))

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 126 12 1 :=
  .split 2 false packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet2 : ClippedChartTree 126 12 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3368255311397690212880664218827256661785773036952051498966059772210790959785535334169508736210903327747875794321534384676596840660898936643948557087820240207397661658788374965569666795864311203279295924738031388626828236082971598048071432696115328 (-1214654571133973262543627/313100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367900109394482306100403933808201884109791943922729583035606013145308184039315919431146466040761280488735178608685650516874222605594305376249392365519944015358838710391881460177052344762643526322769523395166209041672082293233985935767528197140608 (-6072632215424069073224373/1565500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3366781680208024104873846504073515035251093745689428420545279629240357406075469636037522181107216094814607810252077743502608542208488285640420807387924928394288966335754415876496946138393137777923649771995309966652248101257514619164661174106792064 (-3035307823067133926728119/782750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366511938186669125192130198989260528089825098657979946635455974067769023658382705196959156825201385351690263294877540388423617570429613119379749722352996727225754366251406200341044833083536463495045562097708647602335147305829737212010536588959872 (-6070129262738100868030611/1565500000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 126 12 1 :=
  .split 0 false packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3353619045764450668902068468719210363771408982495047810268780254632533455790704372556806664245600789456378792823648300730880330942536039060619139194107209587775446926482590445930815908240835074066185332119715628189391630311925995472481832045039881 (-6046882238632101142046793/1565500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 126 12 1 :=
  .split 1 true packedTree12_packet2 packedTree13_packet2

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree13OK_packet2⟩

private def packedTree15 : ClippedChartTree 126 12 1 :=
  .leaf (decodeClippedLeaf 16 3368568395512858831591337404869296770479637427396712055209504570968936150440620770430103975187048618962750208456325433364345846230332016066323414337611173803021304083137494636486389179895842811462571563676605964998282378981293180536122234075009289 (-3036918657036480785679747/782750000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 126 12 1 :=
  .split 2 true packedTree14_packet2 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet2,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 126 12 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3367125395514494027683571386366206841636409538395895808084879286481788267947590077711770677101034319397632581854247582121942017286213473864660256826238371996176276159375500990898613670266883577759959480857683180344799821509173306190471139955339394 (-6071235386452898046746793/1565500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3366762822229706005124389434700110557456101369539697716527177389469521626248020085861409022477491529808980796579043878338759306732658570689439766267848217873983282482835581360326198477689238200312866400248552964273042078148271304268826158045032578 (-6070581589459081295903031/1565500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355211450961202907544955044313173402756873025456939722752284140814237565297638863708832804025444017684190241279738078477656689984719269940175626447754799189845738905189780129739437225523084036622705077762773088457747649480420390435956743689609346 (-604975347219984639344439/156550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3364056129308584016059984549568157831575781166590271941777342078694044418396667829925082545758556734078348355897743178349987314006106853780271994504000250776949528495901939542192598021024208768549068497754801328721647007875921593083419912945545346 (-6065701159467535968931689/1565500000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 126 12 1 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree18 from rfl]
  exact packedTree18OK

private theorem numeric310Signed330BoxG16S9Grouped4Support16 (p : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101/32 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (101/32:ℚ) (253/80:ℚ) (253/173:ℚ) supportGrid310SharedP253D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP253D80N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG16S9Grouped4Support16 (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3690505539/1565500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((359019739/313100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(778495053709/625000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)=(778495053709/625000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14163387268877/10000000000000 : ℝ) := by
    change (1:ℝ)+(((153495053709/625000000000:ℚ):ℚ):ℝ)+(((1707466409533/10000000000000:ℚ):ℚ):ℝ)=(14163387268877/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101/32 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(778495053709/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(101/32:ℚ)) ⟨778495053709, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14163387268877/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101/32:ℚ)) ⟨14163387268877, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S9Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1754323661/1546900000:ℚ):ℝ) ((18498477861/7734500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (501/160 : ℝ)≤p) (hU : p≤(251/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((589305113/517700000:ℚ):ℝ) ((6161053713/2588500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (101/32 : ℝ)≤p) (hU : p≤(253/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((359019739/313100000:ℚ):ℝ) ((3690505539/1565500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S3Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S5Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S9Grouped4Support16⟩

#print axioms solution
