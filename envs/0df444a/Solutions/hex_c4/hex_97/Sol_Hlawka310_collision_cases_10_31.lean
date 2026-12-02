-- Prove2me | solution 1 for Hlawka310.collision_cases_10_31
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:59:48.814609+00:00
-- url     : https://prove2.me/submissions/784a0bbb-844e-4587-9bde-baa395ee1363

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

private def supportWords_packet0 : Array ℕ := #[641942790124297048294339627534647456247994075853251218771118551659392714142781332338428156745695667644467288487971110817775234686603307278356737221774779950923734097693190596532026530360803654397719623085964210242049821724833209072102306830393230222292196980405895546341535568877403961099890225110206037938843718454264892592744656017202720993836474709867308352692714106633648243515163181584344483258106805084472080,
  415808122551746560064432363903032197863821665384302635955654714269190868727607694759538012204068746390578683184564639171644260011254105620280829053537353801730873804196098377629680848345611668858289948280683026655073551132045936478342568761058694024352318840077667942020431807907084896738811843035023602128859209239918902185230555256554490433477943088708534705696336376141702480455907864630837338724610998101428334,
  644711290319372105165070763539373903561401353842281644061324170511472319259968637697713063056621255125810825714262317647034569581222454270726475821690919945233993862967055882529298009401099066332978674486029443374217020942550444168265771214687016504848010410068888539879541244924440695989285473569199754657855688959341876832907740911123379153002632719797468347443005407790745942900393993117374281380040407293187637,
  657401322466137005773323419807935809347196969097817646119862241282002918512779154170345592001592326529048713971765360316127397004331146648581323315985183102442481911249564742039936963973686080633385969932121331547840489098979665138936301507081481837961108372837012529971654312364686642746007203080296535172769254788438766602436248207804385453221634195116945716395853470798627415904759276990053996429766064125158727,
  903836955705535717647624505607999028284526202299585709348104834227724262312018495150344386132371859630346743096503558277275713578278068892908471645332620283762471791955333208685711849134123863931912826566902823766610330231314561136104646174799166499169322818469293434133669877336047334324673763948718023712037527106936069312502002893197884716299123835388184728942072086765024360870522764338190748926397829471538166,
  622703671413725565121354076797574889836684030124638967978879028288563180295976418972452676286371625466477182247456234938037324458066967343598287584074081371638516056710631911411572598114713023042313359160028941830045544344872211796038705024386164936634579487155935446669338503604248879978402030503476737357808589427335609846449817772488831908250139932974085039590433669914785137083700514140275922419415552173433805,
  614515122278722554521262346826592247190606150633950792294790479519696313340233352721091922742400143822400725026389725173742279598180666183560579548662462050890302244815746385782123222878314244210282411400951767521649844755584785615761039822017384026939205104496213983070578459086607771587989258178302447120021856365472937861494468815515500998901192722077203628400519384195309875666358252765644605304820231836377592,
  479840699015222017161816628451209348098286618890834660598862932238229770862117698080326644058133945820040251065439917983557885808064231829181363334038408129982548827430064181716045199692553144043927720965400159690616909135453856595989572953667140390811464375832969134988436998663907955616300419659727633709059967201679778679252840723114023654932494993637365847944101063451041896923791710337263102983723594348327326,
  779195491065709973412458832331806530856813133003720766517819009392184671099118424827093595993421853111859020621555024230505028358793931101487421857543434774120897590252621338989503658462003233933526319181434893457267716629400055089947866970447212255406464506131221480657097584837083029687711237400252109454044129763447067719789899429038425590104624279024216140585447195977857359006717762642844723470092168308406143,
  668626309615698807704925428456477501915574614196785566769050515017115179014251860933327803002296310239978735690546332198659321374961870960887329822767810072468800990739779233992793716723900356716861668356751850927578051551745692076145746188275327730794225792166964829805119488748737761431641208386350995208475766871472552255531667570569886669164405123539209443033803948364064980295016762392060284054611774798001768,
  613759097221296194803877118859027588364128221078436945094062391745411966427621404461391182230380993809071548877128460697176384286930298462439455082729805891947404106503392159142784029179968348645267774469808336351825385887253535764013664340526429813380179879156624363183487627785199495972706002762270014756211478521151843699005829219741080304540880309289175361734054492526932048933791530259849204024801913695922146,
  947394798335195767728358971534397918793693677040808425119466484266375381983343656431893230295409167574107566439056114706985607500213381393901025539166589066131821262094642370760260811680736791511288741063973723939095165518730939124761290415762132510848883228520802537552157033870269223684731382964211261250960323654593500507404455262974007192777048387641037675300309337285062411976921216849599922451829094703078459,
  385967578945312294245208153899951669483374887045299651096341219852484090162252758121072628572843829571975451673734423691313294580682331672530538387813617234688463948553424006987677498457433382442020673396701846427385164284199433186408981157645874769349464783625629570816861087337742432079160192730187618812118793084177533551694269262728836877429432295510632511692333705470120654559692468165189075051528425794099677,
  397235134383579214995632734057854421506058567601744215737405783996073119428820011722721321286477871151037736223516128767008274704519985851112680281703852150129998275475841513333415511360849150171294242077624149766188994470574294863540421562824231590387052148111123625256222396606978597070266881266242850271961041482562378674392063004092889209736869943749696714004354138934168644255815119049905283418122945975310248,
  820772567703897208981452871006446838819388989046045068674223108382769447570016325879021688101899732305743110325144740358881053252392911223785460684073006205136940361304594721621677382949475778676003941650238767351405336579595924739681483519829326859212516904963695842707768522049762990146805194636811144626222202770960067338845724055296044708518619935715387792779312422230296947227564327393270265492085775189082288,
  636519253683488463691208530693692129849514132842099119506598612133062095220000301051316114295038282798379301954647512435277637940761602034201868263373911775997982623829065992437702833126664058409513001875137475839319479704844605195640761200324220818051722268108462229825428073325086493684027033952542642321499142475569915097385093780863466836830293451081940640659388659492335086545148404021330008564393759864038974,
  623573756674898305294093283468689936039446724852833147126884650123302847677146436995250642092383893021901521171794766961245020325424579866954439558014584961820829005814728365632777204433912447785801619005410771699879815972973889047349044394243353089002195311155753269983994227981803161365547764098381096222872869929591860867192359366967255710579415370812330253568789247499744755818062271436278318108196387081437138,
  635374192207022564833560313623874809504110221127680355923107581551580064455973209943021124611272944864085743088461670570023566373202206253711451960054944726989113088424807780517361044079343158494415735665077597768680924951195053753953441584685400908136206899998703880688130877543729420179558481505754055580900207153438127736215389813034250436944127431423117507996494293177849634894241291419914796767724162365455082,
  667577304878480933883343325551050363890553128938966440293035397120421691151047506303187406943145733788151296058241047589753095232577958237176467672824840485498504035881572096225955589334088498875733204464360531803961813876695600140396965141928755296798036363326172552006756951464914144984070220643692707165470370287867286545217196405687314078898799863955439434812293570808157874600979652161416257693836103061949951,
  755995455784185660182576765168571596474601078233297069014995395996514503834768556851447630445646455688431751357979254767723415194883769913053349203887004515384141921907667407866942252572432555183647230023574387477385097845467850281528453118136074946180410716465255697781946293201673810147855221647061306851912891214594182035422569761146335113178049842867894786587508391809993372566725767080708232437440440636730995,
  741578516670328394175186282336649133669360007607648302704194574304532142870582626078550048510294202039182152656322610317037162065917972926400685683014448768587849970184238598022845149684570819488446814670171031935772741437730425531633847728701081630109979627993412981393917079067308805478708302081912672999564520751448135746047366323758296468392792228279255146492874607697498489240028699857308190112464831330181836,
  867608634268234141459697484431685909548405668721206869594110863280321720417381033267733979700725751175855812746292677829641602923153063008513211255568638607771063603349575591345514374632435127048077451480006417096787495181710823943568197282714752354841113516469843080003188987601025857086417532365328808035972422310850315794927768292366666267453311679946858509635681252943375967006497805288831955656822213087567775,
  14963835745879903750638035694077382925032824305712320696769719160515288361880404012828824818977686595707]

private def model_packet0 : ClippedChartReplay 64 356 37 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1237750336103491129586337549697140355009708319150844192054141728744870756847671258383298662714803185001176259103455971611719017541609663952884377776879560650483858427678813374432640132848485356638279974498781201182983543364558142065347002602782976 (-117608612158553219091/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 502464164986946340888063317839867332710099032663347478239696620452098564411946488482286595687776492089473565551315084912998632123625152398950129214691493773218809951254738810709188298267424458911165194310787153731638099509294063715849720245735682 (-937101501500321950449/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 6285899019515435220784419872147026684441690389012336846840698869687428395041518571662724249824996985828009762077946155860664854074431370029682451805427655339053610525818904719695491331 (-941004723252555208317/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 533716260190302875211586056078213522461586511121986280980428940644515272535839644618258773291669278545038850096908623733697944130918461468630116078138493607053130654577310662708330753 (-46903677261836566707/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 12 3326130280258722591096145084502538924344231448203470389470567775180041933541847024334559062222065513250975281456454292503324558661833447425666222394543908946291150822265474605599588609 (-940651374208549827687/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 958847973639641465075142440104147641712076349354697189040581914734540105970861255509951472832381048078400226125093343068824875786213407811592655155809120293751781899015304415947912003547535147619225237586756514761833625479177230354253353385255042 (-470640721121770632447/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 931427014537129623796474370169031785856030124274017180398629386426197149981554582719213997840288658527403443056701422570923765783268639343280770533341932114157662589368981496949900812155676699838336294451761154258767280853534443623598299876851975 (-940599503984898988821/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 376978410670609752986910189143379970509086962507803733983727439752871119163015697869845793063059873336373249560935448177247991543886386658386020598154336015185502121318396487101872622242517290995702285918129608199648228253836313636790172005593352 (-376293604353757405557/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 546641583889972045251955808860207803734003648562756915443724146403123829524070889699567276925694765472869813865509420305390764486824552906368742527968579048878078394108496462946252983405084726976851080772448785113550434341820714296794492304883978 (-1880957459859759708651/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 803568645241530690472242311089637803502561608239886566747252009921386165000288360747996444668450124996601797806283406647139018716107092897097429828975643601598630873041731065226189320968917208470815574053715149053312835487546942625167186254049547 (-937388517787426219689/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 827687895322512419759139204753207028302755308230935283997246879744315647861582930849190841779970937940205424672797476485958846587074027340783749376198966931689368920029583696120884990583630475663387483921557434874376024826318447683036723541831809 (-1882675663182472555863/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1476650732998935779537244414893073404019844565418023311247000631670551963194338731412314651855279491547152307070236674289835495420204464608107369867218576335895974173545721116799241065414408796188954269125389801530935637933585816856407152971178114 (-29080647085367779803/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2309503421532036067491557832306280985107931305757403265421705329826745925938201564642033816850467403297273617616743397627797020660247665954516405223095067919421002558857561619920290349679082211868860062256246871571227540292131764704672447253590286 (-940473098938942681701/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2966279140463147204201113440382818755166024178559772829719235071031283190468518008100746416136432727982236444758837272829730398283632524285207557398590322680415467477686631567729480421793765399004268620110595857313194052142256029374419808314884226 (-464790516050591114241/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 679767606446751290463941083325852445996643763521252327325914820790204536287876479642841501006135327758491406062964542298119014946137862781002441609883662777146104664158484400045374357793378408278018315600298465308150054588885338931259048279847184 (-58748766697164710133/15625000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1670152995505373399525451244950100369322339018513204180978985462629653226506349021596569320554577623642685053812191615745176062358602292739863617526287544229264921562824774388036462644990687010692803982595419150137701103010584855791264808714539138 (-1879205308301699967/500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 934225548938291564138460663388601362564827762254226331633470488680157579851419188940095503526871487683739933501658160258494912924028816908372980224790594356999674773070780182455632049957338098709844568908910577356289406852087203359668318525587587 (-466823976588763551999/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 845495088334831750606233842944910130184128800477210593130475390881751711980625083189402530184499455151062468353914005467017826257420219205988610872608404457037358206248722822314898182763843183626638140134812251120948569647662315072340066767151380 (-1877611648036966081617/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 334348804617816483551165529122979861580328756210983887544485176784255754736228645945464979338593427582629129898733333141470792951604711117194653889419217993449802864398131083571212721589189132645864552239290151242904920746902293207930591175405698 (-116686303062543284541/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 663785261446805407767473912479915049070756213626975331053851139746128082498256141535517093420686339296939149392368974209100008463313646748009664147035449177982126102704562104873048753484878505097069551394738034737420357567555671460064997732073602 (-1873555286527025250951/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842123874751001965307400461911340607879546796185109659936616739749438267533249206040365024044770530813960187218141004094966411329925322896837788170759425219043745861234876391947736476140478288467773610664197981389533813993417119133547002084098178 (-1873911098109354213/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 442237121860224105426214335549187928589934638740789555709759730433995427272845791818951867633777087300583803887897556548008289899396371834338301238838635323317273464313454920459299513350701005317139578220836316884938255831992759288478853274472577 (-459042556414336334901/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1202304525818733884296670452026831691979827878079018798905962170683255844192975089061076819407385829544611277217258407053558126440010513034054586858608379261536188375599429020273110587265487916358227395369219888025413786613997472354367384390140034 (-470567069102514474093/125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3184425707093292711125099118812186984670950971397318474943284794008065151402970034416075475731385905828750097258182046006061764803039349144251443807560279462965780206892498330424579344542177392445572631907530136448891431978680871432875053291126914 (-183385853591160573/50000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2688258570814183059203091691866717071674419873242954510694858304997829745535419669626868413897909145094782392211388188926407187879833886846613385696696257769863216754436317041884943836954061976732990434428160113173184523251274454355743059786760473 (-1875244542592801725231/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896582292635960528470494029893505909862462848701323194004088104265449206934719021920295033168714754761473363664149255511161639966246683457352603126224212838138783802381607617792917572538119590440654133314130789206090191933302627638987539707306266 (-18682840519355901003/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3061478616943755537715502959245699218568519033135097196508125618009023916746804054945048713102271847185985842494786631106394140718993258136131089329232417354850531201043751501188453019085135530668281052478484005178724245636409550726200493086019714 (-367955416582034471331/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2364772509411666866345767429667470041672554052026272997900389194416988289401830234584561470444004725059938484349204033860323032735167181096757800531734484305785326392191457613101562975035275924797653326479961430709542546657984993052874659625599255 (-58833094259673293067/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1687299742525661112751948613038224151350070793775701621144040139135545167554258158979259975880207369135497397989064699937479624974713337413284716075797840276733706663910784886709249229821045617718907127748503036891496397075293830201576761314935063 (-1866159306133924008243/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1894343830702678973748980714290133015230243826514139071676141265870530493425613743604510505690323897750450781235565423660964975020478552037098341343352386420874267486113271208933024380006824284253897200346948433716300263417521291354704542816256130 (-228119882650174911/62500000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 687343642954415287340602542880595122147761114767568473515140955867446000427455138070479397191675867331757677309084702711115483179747329829069010698900890161127246087972223754789504298400102534327454661468733251223935211221627967482403401148064000 (-931898289271595919441/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281783402912817741219496473946136996283975696755684548694343768935331686432689830128623535252527607212914577556740753547286649766908390898872190841528208554925359126121352049783546407639276265505116333763374125516654481921313928231660980320739584 (-932425666462940859921/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1355774816691818179605527897739866755844390218486490339130128353728207523968271782418142984395284839648410903526572310490870238714461546775869753139179428687641438546221742563705236725685114158627531518047206044351019297397792290510824879790850307 (-188060314972562412639/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 437795208417602526855447728113983631431472084355645306691278316948484813384833962178593683944690210619717299390202659446473399914104136011734586745331048212244977466705758338692441050741875628435957491316206253913172301804876156823879201756926211 (-939573473701912746171/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1288882832670118276250572088622742295463629142872646503625549559988042413456146944544078416354961697121321316765373035097892562054521264512054236793137072494233377260519796796632008634008230484167259584896637041036642893290061058426875472634343680 (-1860719569137400709139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2524249040332098902334951287882662519933840727483019859290837607485044004369710285831766429345308408720149649216462797086839185636652591009508437657876527725195144528007881537880765484266213761260445305877523362736840996888791975179503007924318467 (-940550943682595022579/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2835190248409475029343238245652924031267121957852126901548835382574782134051803823850379788678095154986590797658073183224649448624845919299807030338144715004413022880292462680887271318905354869837562661722735205356216915666097813450987531395018881 (-930593726724209527587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 664098814406738768865308378325740080788199523723929725111393122683104843109337323784042875659462734342159672649482795257566830528044578769646985388921408709787405120669146037488027695428714926148304305188146508379057712158411022010522793903005954 (-1879604999854769809797/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1604693149911654637856474739030682188180631493059294649013406575853285609508035152589080909114447871349173499551857366788653865717662703602427966663576349423406028701755847899777496587293400442682819898146461268605029374426174317231547938951512321 (-234691619601209073693/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1087962247825514346758829375841183615803859640984178636141144345881286803761758556179856239102695597669880488622098450628457945694721245869775922076613540764144559137267810053036037516800801126718325340517327360074088552526199215768054542088204418 (-933269126792980142019/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 825496280469399262481339262699174393901215235639670554852167697648982713963811200536389300180178298516279129274748954230817169228793941439033865910076974129631678538472057848990068025060408699538481730914706062277511598941842934457195557284819074 (-1877599467978531584961/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 333619881243190839935071563664144636400985304921199989829897103489786601093624883921808588407033934023574505241796511863311540029642501045486314824088471947960762843722601432569242613258721759472160509887464897764114263970379784514567107873845505 (-933490629272556740979/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 571141640107706430902693311654080829795751446558881708798304332020536244401082302272927522619284238632162998768167154629084271947061774382583430322520719561253555322598447736964788094676708982616727994373825468231358430813363997807550320801136897 (-1868600116949589161541/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1817857199038418631546166249498030182285300959014637993715813453229476500195678573143287582421588424309844744685633739105277223530595814846008178514948847804003252337353670694478213808417571106432714295072478900586458208689263982850237749247508737 (-936554909375117727/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 60513898700572794022438505268351158169933839267491865437195075734680885315043724242465287364481895494456680852758623342725419614880435630742729170966849079808650372659546258763574179525637573350244773539751624125192463713380491677347369701761154 (-1822982528093719581159/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1486170183150607373531349496024390043933214748341444070282940016784282549616039480468483932024336186256375352546235806487498454660801829748383180771241816867049724807186986707026298846604830419877202727699021043290820435341261519558340356310204679 (-234783429033389214561/62500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174922770696114815697268168233279448000871660100336060773340435766479076806983474020221027664353480347129505800313486548379831282970830086530726941162666198051270241241084876592189689694181554333076049905682170621106044399170519232133032584380545 (-457096483474662549/125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2691264647164568122660180473462101318088026312353941089086746569168411417095141117526844812484051523247588348502347358412528288747771708724020648599719121405298877542008627004821145771376311968064587612604550902924366265806155753790937506140786947 (-467566826881906057143/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741398452288283669950726183322467840700796726496125263501260302122496226098512933235805635861829391369004645489719783809938780040141176277441721936417037370080341437213374342459844616019604507933980666453859689024615460131151025605234560394883331 (-1868465619309661925499/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3116252604751744934454278315784875764834411050690601107880855344190289912980623245521958886731642143698483003994072358048498386189247098020232948458728338968958677738497984262454082181659571761393359064547384322144394881031939681550308955320647937 (-367756738041844689/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2347512588474539765657216377753998900881598366436564809667725377102550338331789538459269345065877536135330961920893819873551918133908220849471452961623915717187016885624972166143234135700249038657567551652857221358978408209615636243414544480632962 (-940826581921418174469/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1722562911727592854891850392407930573007725304953335278063929493435514305858178527938291546199699194323473136678647808914094882604340804494854839434978934057440903792172383917812189978256524616189873351491468936460692512503524652028369002863427847 (-466390903878756934743/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1957663738555139447554116942504556631462607421024333321300192798477728126565198002108284193764299072456208249033209195692144979707290804527845642256385134022664285849047648791993459300143259078254452673360013241415662191559741261460881916802531591 (-1830717321079450437/500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1998846229194409812037697451171674387297135127044693036309682706211165012363290063809830149937360847567042374031109342211822120734352623181992779449225900888583969376197021502645051029483569105283878183391912136426466539858973260614544140658114834 (-47071379693613303357/12500000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2061907855675321441753270409822778139045582786460102087523942687918067578732184339372542910682453638012952517216001979972707878194244386620640860297398494214303689671355803945468019958032565861658226342949445587485744950239717074545590980650434688 (-18719705746352498841/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1450482084310167829492449746386774733427508319615896865074391927319362058396877311305671903557521919442207199592823128540616619919238875073918137869812534116674342044600173245709611254746738610187052189487370013657162789422054421645052724815708445 (-187641140062944551109/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1584760110547952516288786711968435685988376461332110086706172303064916255896735185335840964936495612315972587538097458756965159857079635655352348799916262481551954761711751217181775317021338543602075841800262447862925310724908951871868743024930945 (-18783614155375060401/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 2660957896922242276378688837569860697736584824789642933040893955788629978237801751223516289564591086679471530767952781178310590434311799493754673650309190953629325885714 (-454003537046357039787/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2258551143683616260281897394713195094778250795202631303271603889505286697105446118363439750495592830896558258965536322613551196603463272913542875347134287539185916266931354022867595003844970644668200058339072374507272601064574952411148307136413975 (-1877217578125494621/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2381447077659926271707007445578243181155433781543276328905647283479975791786975835323660480854253323940378862607162049023533379766106083961840441775319860893976264856366692390388776776783923334288356452434662912195713271600147044231769864588394775 (-470574041034259098603/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1212829205193093253798142183976820474855350102812007089420941720455249244984568956147491514003996322776726572071409466569769256805304711633291282792455443567147897778873385499529622117803163644412560130291351395273509009660766010590953358758973719 (-1878900322341019007601/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1113129392002781655991245355795769914791236294298952156960292405390424543812259453913666585314670294338746227606949040400188494216659318169957302083435977172140308817866589989710890518770330490825797365096840425938814057819024559632477291731124503 (-230418654500720503419/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 875467735069832894674626973144445723518781379545948153339493889678502340145091052679071009237485613315831830851333473665666715417751266411025898992512588360554279036922260044774789635595207958664303469231398592956249287138454824035174127784329495 (-465051218303731665801/125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2187954921362863513982214858554483133233501952668688566605219178658106829434286581750758052592372593091627765577223138954303105777164368805954903119125983582699784382834579596113956399080507274955167424143814860626919285340838562478702484666413187 (-117340548936377121/31250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2333006375169672078874982466350589812476777111658118597138773476309301053037110024270118091801482842677682262792020075590126856912221978563593033002170805147722525438560951636165705365158946590058696280528964077466079309884679210068915022387380494 (-94142101263862710909/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2070991358336512280364255000445685031238846013648875304973869923663668526535599837075866960954486343235617520511222795413861080188107649697350557474949302372388890157145141150895761636010065323620798002127911900990548574341885360712159593323741313 (-37606748042628093/10000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1280293179827862873301516902019093493633272496107363687578988673087052705679849690312811415016892222956842046942706661630086547085470615911105634783490354258201358325633019337607460138170835697779720600219783627781264635964934792646747712586436736 (-183769353630048345027/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 881140470207810882234982457075575749688738877927799289463190742284194680961030917569770468821903153745635969415376551830670784773779944306816476935847323847932831655097658476615817793609075402891306267145938552193579468359376994620622426232226066 (-916755420147549338817/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 13 37630544369509729508040235118498269661397186958318923117035071353522452903228459222159455875608535027133908435534687323130370733086077660925728101939741935028671952350701082689860051419317807619625090 (-940376430465970128399/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2065946276103959803650085205472761427252934161169022470834364873286013746477479774717952112819214516382412407433935970712751148419398895005017755181721433937841168565660346651686741346690583872156867945616054377258454425239065651475873262879867160 (-187774006524086347671/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 715704531622649545959501095101226366472488774342334909278561234148179849240314999956406346034648388514901283283240255863541656063574726193998828177044956050524065639114288222829090343413545758022489492743222694144592005660699349592720699869794584 (-920667669605554225917/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1042506419483503395586404532337714366627670197989840721876174069094241786602685519417370750456824889019175354935651865931123733034857079091970988434412091866873856340656258792649372472790423181289886431208512383720519786049881801460883275883905307 (-187949201698427160399/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 12 2240186750987666423894812010862885174006193256570724894122646994423114930867222549799218777323245345827854388113665994578348204133944480468530652882121362822341600001182384537330417943 (-11603867981209339593/3125000000000000000:ℚ) true))))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤356) (j : Fin n) :
    Fin 356 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough356 : ∀ j : Fin 36,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h356 : j.val<356
  · let offset : Fin 36 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough356 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1237750336103491129586337549697140355009708319150844192054141728744870756847671258383298662714803185001176259103455971611719017541609663952884377776879560650483858427678813374432640132848485356638279974498781201182983543364558142065347002602782976 (-117608612158553219091/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 502464164986946340888063317839867332710099032663347478239696620452098564411946488482286595687776492089473565551315084912998632123625152398950129214691493773218809951254738810709188298267424458911165194310787153731638099509294063715849720245735682 (-937101501500321950449/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 6285899019515435220784419872147026684441690389012336846840698869687428395041518571662724249824996985828009762077946155860664854074431370029682451805427655339053610525818904719695491331 (-941004723252555208317/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 533716260190302875211586056078213522461586511121986280980428940644515272535839644618258773291669278545038850096908623733697944130918461468630116078138493607053130654577310662708330753 (-46903677261836566707/12500000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 12 3326130280258722591096145084502538924344231448203470389470567775180041933541847024334559062222065513250975281456454292503324558661833447425666222394543908946291150822265474605599588609 (-940651374208549827687/250000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 958847973639641465075142440104147641712076349354697189040581914734540105970861255509951472832381048078400226125093343068824875786213407811592655155809120293751781899015304415947912003547535147619225237586756514761833625479177230354253353385255042 (-470640721121770632447/125000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 931427014537129623796474370169031785856030124274017180398629386426197149981554582719213997840288658527403443056701422570923765783268639343280770533341932114157662589368981496949900812155676699838336294451761154258767280853534443623598299876851975 (-940599503984898988821/250000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 376978410670609752986910189143379970509086962507803733983727439752871119163015697869845793063059873336373249560935448177247991543886386658386020598154336015185502121318396487101872622242517290995702285918129608199648228253836313636790172005593352 (-376293604353757405557/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 546641583889972045251955808860207803734003648562756915443724146403123829524070889699567276925694765472869813865509420305390764486824552906368742527968579048878078394108496462946252983405084726976851080772448785113550434341820714296794492304883978 (-1880957459859759708651/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 803568645241530690472242311089637803502561608239886566747252009921386165000288360747996444668450124996601797806283406647139018716107092897097429828975643601598630873041731065226189320968917208470815574053715149053312835487546942625167186254049547 (-937388517787426219689/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 827687895322512419759139204753207028302755308230935283997246879744315647861582930849190841779970937940205424672797476485958846587074027340783749376198966931689368920029583696120884990583630475663387483921557434874376024826318447683036723541831809 (-1882675663182472555863/500000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1476650732998935779537244414893073404019844565418023311247000631670551963194338731412314651855279491547152307070236674289835495420204464608107369867218576335895974173545721116799241065414408796188954269125389801530935637933585816856407152971178114 (-29080647085367779803/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2309503421532036067491557832306280985107931305757403265421705329826745925938201564642033816850467403297273617616743397627797020660247665954516405223095067919421002558857561619920290349679082211868860062256246871571227540292131764704672447253590286 (-940473098938942681701/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2966279140463147204201113440382818755166024178559772829719235071031283190468518008100746416136432727982236444758837272829730398283632524285207557398590322680415467477686631567729480421793765399004268620110595857313194052142256029374419808314884226 (-464790516050591114241/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 679767606446751290463941083325852445996643763521252327325914820790204536287876479642841501006135327758491406062964542298119014946137862781002441609883662777146104664158484400045374357793378408278018315600298465308150054588885338931259048279847184 (-58748766697164710133/15625000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1670152995505373399525451244950100369322339018513204180978985462629653226506349021596569320554577623642685053812191615745176062358602292739863617526287544229264921562824774388036462644990687010692803982595419150137701103010584855791264808714539138 (-1879205308301699967/500000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 934225548938291564138460663388601362564827762254226331633470488680157579851419188940095503526871487683739933501658160258494912924028816908372980224790594356999674773070780182455632049957338098709844568908910577356289406852087203359668318525587587 (-466823976588763551999/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 845495088334831750606233842944910130184128800477210593130475390881751711980625083189402530184499455151062468353914005467017826257420219205988610872608404457037358206248722822314898182763843183626638140134812251120948569647662315072340066767151380 (-1877611648036966081617/500000000000000000000:ℚ) true))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 334348804617816483551165529122979861580328756210983887544485176784255754736228645945464979338593427582629129898733333141470792951604711117194653889419217993449802864398131083571212721589189132645864552239290151242904920746902293207930591175405698 (-116686303062543284541/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 663785261446805407767473912479915049070756213626975331053851139746128082498256141535517093420686339296939149392368974209100008463313646748009664147035449177982126102704562104873048753484878505097069551394738034737420357567555671460064997732073602 (-1873555286527025250951/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842123874751001965307400461911340607879546796185109659936616739749438267533249206040365024044770530813960187218141004094966411329925322896837788170759425219043745861234876391947736476140478288467773610664197981389533813993417119133547002084098178 (-1873911098109354213/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 442237121860224105426214335549187928589934638740789555709759730433995427272845791818951867633777087300583803887897556548008289899396371834338301238838635323317273464313454920459299513350701005317139578220836316884938255831992759288478853274472577 (-459042556414336334901/125000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1202304525818733884296670452026831691979827878079018798905962170683255844192975089061076819407385829544611277217258407053558126440010513034054586858608379261536188375599429020273110587265487916358227395369219888025413786613997472354367384390140034 (-470567069102514474093/125000000000000000000:ℚ) true)

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree13_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3184425707093292711125099118812186984670950971397318474943284794008065151402970034416075475731385905828750097258182046006061764803039349144251443807560279462965780206892498330424579344542177392445572631907530136448891431978680871432875053291126914 (-183385853591160573/50000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2688258570814183059203091691866717071674419873242954510694858304997829745535419669626868413897909145094782392211388188926407187879833886846613385696696257769863216754436317041884943836954061976732990434428160113173184523251274454355743059786760473 (-1875244542592801725231/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2896582292635960528470494029893505909862462848701323194004088104265449206934719021920295033168714754761473363664149255511161639966246683457352603126224212838138783802381607617792917572538119590440654133314130789206090191933302627638987539707306266 (-18682840519355901003/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3061478616943755537715502959245699218568519033135097196508125618009023916746804054945048713102271847185985842494786631106394140718993258136131089329232417354850531201043751501188453019085135530668281052478484005178724245636409550726200493086019714 (-367955416582034471331/100000000000000000000:ℚ) true))

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree19_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 2364772509411666866345767429667470041672554052026272997900389194416988289401830234584561470444004725059938484349204033860323032735167181096757800531734484305785326392191457613101562975035275924797653326479961430709542546657984993052874659625599255 (-58833094259673293067/15625000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1687299742525661112751948613038224151350070793775701621144040139135545167554258158979259975880207369135497397989064699937479624974713337413284716075797840276733706663910784886709249229821045617718907127748503036891496397075293830201576761314935063 (-1866159306133924008243/500000000000000000000:ℚ) true)

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree20_packet0 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree21OK_packet0⟩

private def packedTree23_packet0 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1894343830702678973748980714290133015230243826514139071676141265870530493425613743604510505690323897750450781235565423660964975020478552037098341343352386420874267486113271208933024380006824284253897200346948433716300263417521291354704542816256130 (-228119882650174911/62500000000000000:ℚ) true)

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24_packet0 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree22_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree17_packet0 packedTree24_packet0

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK_packet0,packedTree24OK_packet0⟩

private def packedTree26_packet0 : ClippedChartTree 356 37 4 :=
  .split 0 false packedTree6_packet0 packedTree25_packet0

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree25OK_packet0⟩

private def packedTree27 : ClippedChartTree 356 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 687343642954415287340602542880595122147761114767568473515140955867446000427455138070479397191675867331757677309084702711115483179747329829069010698900890161127246087972223754789504298400102534327454661468733251223935211221627967482403401148064000 (-931898289271595919441/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1281783402912817741219496473946136996283975696755684548694343768935331686432689830128623535252527607212914577556740753547286649766908390898872190841528208554925359126121352049783546407639276265505116333763374125516654481921313928231660980320739584 (-932425666462940859921/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1355774816691818179605527897739866755844390218486490339130128353728207523968271782418142984395284839648410903526572310490870238714461546775869753139179428687641438546221742563705236725685114158627531518047206044351019297397792290510824879790850307 (-188060314972562412639/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 437795208417602526855447728113983631431472084355645306691278316948484813384833962178593683944690210619717299390202659446473399914104136011734586745331048212244977466705758338692441050741875628435957491316206253913172301804876156823879201756926211 (-939573473701912746171/250000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 356 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1288882832670118276250572088622742295463629142872646503625549559988042413456146944544078416354961697121321316765373035097892562054521264512054236793137072494233377260519796796632008634008230484167259584896637041036642893290061058426875472634343680 (-1860719569137400709139/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2524249040332098902334951287882662519933840727483019859290837607485044004369710285831766429345308408720149649216462797086839185636652591009508437657876527725195144528007881537880765484266213761260445305877523362736840996888791975179503007924318467 (-940550943682595022579/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2835190248409475029343238245652924031267121957852126901548835382574782134051803823850379788678095154986590797658073183224649448624845919299807030338144715004413022880292462680887271318905354869837562661722735205356216915666097813450987531395018881 (-930593726724209527587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 664098814406738768865308378325740080788199523723929725111393122683104843109337323784042875659462734342159672649482795257566830528044578769646985388921408709787405120669146037488027695428714926148304305188146508379057712158411022010522793903005954 (-1879604999854769809797/500000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1604693149911654637856474739030682188180631493059294649013406575853285609508035152589080909114447871349173499551857366788653865717662703602427966663576349423406028701755847899777496587293400442682819898146461268605029374426174317231547938951512321 (-234691619601209073693/62500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1087962247825514346758829375841183615803859640984178636141144345881286803761758556179856239102695597669880488622098450628457945694721245869775922076613540764144559137267810053036037516800801126718325340517327360074088552526199215768054542088204418 (-933269126792980142019/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 825496280469399262481339262699174393901215235639670554852167697648982713963811200536389300180178298516279129274748954230817169228793941439033865910076974129631678538472057848990068025060408699538481730914706062277511598941842934457195557284819074 (-1877599467978531584961/500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 356 37 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 333619881243190839935071563664144636400985304921199989829897103489786601093624883921808588407033934023574505241796511863311540029642501045486314824088471947960762843722601432569242613258721759472160509887464897764114263970379784514567107873845505 (-933490629272556740979/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 571141640107706430902693311654080829795751446558881708798304332020536244401082302272927522619284238632162998768167154629084271947061774382583430322520719561253555322598447736964788094676708982616727994373825468231358430813363997807550320801136897 (-1868600116949589161541/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1817857199038418631546166249498030182285300959014637993715813453229476500195678573143287582421588424309844744685633739105277223530595814846008178514948847804003252337353670694478213808417571106432714295072478900586458208689263982850237749247508737 (-936554909375117727/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 60513898700572794022438505268351158169933839267491865437195075734680885315043724242465287364481895494456680852758623342725419614880435630742729170966849079808650372659546258763574179525637573350244773539751624125192463713380491677347369701761154 (-1822982528093719581159/500000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1486170183150607373531349496024390043933214748341444070282940016784282549616039480468483932024336186256375352546235806487498454660801829748383180771241816867049724807186986707026298846604830419877202727699021043290820435341261519558340356310204679 (-234783429033389214561/62500000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174922770696114815697268168233279448000871660100336060773340435766479076806983474020221027664353480347129505800313486548379831282970830086530726941162666198051270241241084876592189689694181554333076049905682170621106044399170519232133032584380545 (-457096483474662549/125000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2691264647164568122660180473462101318088026312353941089086746569168411417095141117526844812484051523247588348502347358412528288747771708724020648599719121405298877542008627004821145771376311968064587612604550902924366265806155753790937506140786947 (-467566826881906057143/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2741398452288283669950726183322467840700796726496125263501260302122496226098512933235805635861829391369004645489719783809938780040141176277441721936417037370080341437213374342459844616019604507933980666453859689024615460131151025605234560394883331 (-1868465619309661925499/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3116252604751744934454278315784875764834411050690601107880855344190289912980623245521958886731642143698483003994072358048498386189247098020232948458728338968958677738497984262454082181659571761393359064547384322144394881031939681550308955320647937 (-367756738041844689/100000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 2347512588474539765657216377753998900881598366436564809667725377102550338331789538459269345065877536135330961920893819873551918133908220849471452961623915717187016885624972166143234135700249038657567551652857221358978408209615636243414544480632962 (-940826581921418174469/250000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1722562911727592854891850392407930573007725304953335278063929493435514305858178527938291546199699194323473136678647808914094882604340804494854839434978934057440903792172383917812189978256524616189873351491468936460692512503524652028369002863427847 (-466390903878756934743/125000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 1957663738555139447554116942504556631462607421024333321300192798477728126565198002108284193764299072456208249033209195692144979707290804527845642256385134022664285849047648791993459300143259078254452673360013241415662191559741261460881916802531591 (-1830717321079450437/500000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree37 packedTree44

private theorem packedTree45OK : packedTree45.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1998846229194409812037697451171674387297135127044693036309682706211165012363290063809830149937360847567042374031109342211822120734352623181992779449225900888583969376197021502645051029483569105283878183391912136426466539858973260614544140658114834 (-47071379693613303357/12500000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2061907855675321441753270409822778139045582786460102087523942687918067578732184339372542910682453638012952517216001979972707878194244386620640860297398494214303689671355803945468019958032565861658226342949445587485744950239717074545590980650434688 (-18719705746352498841/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1450482084310167829492449746386774733427508319615896865074391927319362058396877311305671903557521919442207199592823128540616619919238875073918137869812534116674342044600173245709611254746738610187052189487370013657162789422054421645052724815708445 (-187641140062944551109/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1584760110547952516288786711968435685988376461332110086706172303064916255896735185335840964936495612315972587538097458756965159857079635655352348799916262481551954761711751217181775317021338543602075841800262447862925310724908951871868743024930945 (-18783614155375060401/5000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 11 2660957896922242276378688837569860697736584824789642933040893955788629978237801751223516289564591086679471530767952781178310590434311799493754673650309190953629325885714 (-454003537046357039787/125000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 356 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2258551143683616260281897394713195094778250795202631303271603889505286697105446118363439750495592830896558258965536322613551196603463272913542875347134287539185916266931354022867595003844970644668200058339072374507272601064574952411148307136413975 (-1877217578125494621/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2381447077659926271707007445578243181155433781543276328905647283479975791786975835323660480854253323940378862607162049023533379766106083961840441775319860893976264856366692390388776776783923334288356452434662912195713271600147044231769864588394775 (-470574041034259098603/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1212829205193093253798142183976820474855350102812007089420941720455249244984568956147491514003996322776726572071409466569769256805304711633291282792455443567147897778873385499529622117803163644412560130291351395273509009660766010590953358758973719 (-1878900322341019007601/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1113129392002781655991245355795769914791236294298952156960292405390424543812259453913666585314670294338746227606949040400188494216659318169957302083435977172140308817866589989710890518770330490825797365096840425938814057819024559632477291731124503 (-230418654500720503419/62500000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 875467735069832894674626973144445723518781379545948153339493889678502340145091052679071009237485613315831830851333473665666715417751266411025898992512588360554279036922260044774789635595207958664303469231398592956249287138454824035174127784329495 (-465051218303731665801/125000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 356 37 4 :=
  .split 2 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 356 37 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2187954921362863513982214858554483133233501952668688566605219178658106829434286581750758052592372593091627765577223138954303105777164368805954903119125983582699784382834579596113956399080507274955167424143814860626919285340838562478702484666413187 (-117340548936377121/31250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2333006375169672078874982466350589812476777111658118597138773476309301053037110024270118091801482842677682262792020075590126856912221978563593033002170805147722525438560951636165705365158946590058696280528964077466079309884679210068915022387380494 (-94142101263862710909/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2070991358336512280364255000445685031238846013648875304973869923663668526535599837075866960954486343235617520511222795413861080188107649697350557474949302372388890157145141150895761636010065323620798002127911900990548574341885360712159593323741313 (-37606748042628093/10000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1280293179827862873301516902019093493633272496107363687578988673087052705679849690312811415016892222956842046942706661630086547085470615911105634783490354258201358325633019337607460138170835697779720600219783627781264635964934792646747712586436736 (-183769353630048345027/50000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 16 881140470207810882234982457075575749688738877927799289463190742284194680961030917569770468821903153745635969415376551830670784773779944306816476935847323847932831655097658476615817793609075402891306267145938552193579468359376994620622426232226066 (-916755420147549338817/250000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 356 37 4 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 13 37630544369509729508040235118498269661397186958318923117035071353522452903228459222159455875608535027133908435534687323130370733086077660925728101939741935028671952350701082689860051419317807619625090 (-940376430465970128399/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2065946276103959803650085205472761427252934161169022470834364873286013746477479774717952112819214516382412407433935970712751148419398895005017755181721433937841168565660346651686741346690583872156867945616054377258454425239065651475873262879867160 (-187774006524086347671/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 715704531622649545959501095101226366472488774342334909278561234148179849240314999956406346034648388514901283283240255863541656063574726193998828177044956050524065639114288222829090343413545758022489492743222694144592005660699349592720699869794584 (-920667669605554225917/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1042506419483503395586404532337714366627670197989840721876174069094241786602685519417370750456824889019175354935651865931123733034857079091970988434412091866873856340656258792649372472790423181289886431208512383720519786049881801460883275883905307 (-187949201698427160399/50000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 356 37 4 :=
  .leaf (decodeClippedLeaf 12 2240186750987666423894812010862885174006193256570724894122646994423114930867222549799218777323245345827854388113665994578348204133944480468530652882121362822341600001182384537330417943 (-11603867981209339593/3125000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 356 37 4 :=
  .split 2 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 356 37 4 :=
  .split 0 true packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 356 37 4 :=
  .split 1 true packedTree52 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 356 37 4 :=
  .split 0 false packedTree45 packedTree60

private theorem packedTree61OK : packedTree61.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 356 37 4 :=
  .split 1 false packedTree26_packet0 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree61OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree62 from rfl]
  exact packedTree62OK

private theorem numeric310Collision10S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Collision10S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision10S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_10 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 10).1 (representativePattern 10).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 10 = (![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,true,true],![true,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision10S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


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

private def supportWords_packet1 : Array ℕ := #[20455696498935059604748857057237715006737491761485098800623211143596467032026018676546546969955542815974376425272692891251479205178497800143688890852002312002621637621197784293774374594350752013306304235081695876975979175098465164814468018954279466493508540196783667735135876093661881695382597083292400242039341955187568504215624327195457041985391619429167050806578403977430759490961409733049323994346375561681084,
  74946696201735117280255006860399007983553150030925638271721958164672927738151961714509025047599855799269126614342907224531531787172814242252738942292000490160263488846116460023841481870104608376347998388447613544396703543900529914120081850097851208495493717238158647614372766344362957435735666089431103171173743023877315200428199392829049530336128866700775288631461950539955855877013652348778494926178473042423045,
  159026620257265001380849679982757830144499549320732511179290892953896833950044512435071936010341321151571579032494285792346790927818000127031149570709716433131670696901661511020750975047034316222968230276919149257934041215351708003078015693560826834748229140074170074229653211711857421025595101357249758317640092503159454508621940572829999466176517145381944720125949775866512173131427162293861878840231075685392344,
  662894150253330124012758150864767418858163469635026851839124669387565396753536925018710507223216476624365881317330892657030549590149018734442523163855212522567497008310333085515557013638970691893979321740692499254176177998578851533679593074891236614320998741705990391112421674045859220915451170154502919185095521849429464211365145596488061924883291529780249830440036475820138439343242006667448825537392006995517701,
  625630619668816553197282369693855948234601383110256239854828622629710059108035810871181158887609179043552928093027391053500188881425122416675994734675588006355030312035720406717830634986106202278586365387105035733965573313510548189874980481983402793282202721925271246791354651155609651970955833273404867317341068271626217211016405692688311592649024539344416168276275955325258453412056054512459357575887590403537829,
  2003998096748467794070267809723517311791621506735542188549624028477817546823014294828859170507711147704587217864290773707002703505704696160896930952623999017443093078243251448473545684140506075720026622147086699643520592416238174072180145203510265748846403879907512166875071889588300816954065882667020624427960667724358436193689664059995326624571870337378660270318424446373534736194241182352327905323302804162356,
  660721134050474907226576459589450954068715891490314135263061688979245370563766570073770388452176145423260639426903226185415480137201553121435718194245384610133620073643751361225638522149039449146374206426396144519996613268484079568083251868517568827004599028941300064504353480125951425929150543782140193605509782905779096947463574403568062029231808849250603686742161217995658108093833558502847867579705938159257608,
  19987923029729098566117930822888760476863763979861107436715325248422634960118496047013827504250668749444735413897097468936702932149599612684244075515860044645895326163166381257471813519207775663033142914558273207132802619228170246249264843802958409269190303239630228192010493715021066310726096038861136573272106731579390658514303708506274913235709154385421692009868360317463498344483513270608149568312739615076480,
  694382948071968682000959926115552729921224921249450422334341764265965162539111955814905469353344174199417421516177489699308817364301866168340453073080225890586241780980470382186301773756826235811199949334479212460381439910275094710527667897234158519268688985415700870941216890742417307374845853967160077550383536031436973807924175628739076646247131956795245927712295245955830310504360751316794704580657741532914372,
  250860782189591252572856696988227643158363355565312586665104039556951918734024993087534297034803065425357541678913623676415023798970264949187448030902275511209606932398396915697785105593753961108313394940142616566952531840942599102917388192528022193515750698488433418458143608796818011022719915576281121649933951163923866567807203346029799886849750282280861708110112678320666205003436713541016861747649649246021460,
  442008869666862871980202927422778645353047070268659389431203948946657996126532714110796690613419785957930815383680699896953724016073629779912828769622140837149490110144787125821316455081617999587612502880742278974760492345152746830514776742922899513254436980919694570380442871955241177970503537883470256173495433110156512405654700730098618773581767512697827716971291410828900928236760809661027652183994230863598,
  107955171951387838954062754951670663895892100170061110051644914099364381097560926829514620511422444252787848542973717074361451471756856647656877624699620158]

private def model_packet1 : ClippedChartReplay 64 182 31 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2922146965079926241172041092189166621847760025032830435754682650202283312609247406130757113981295438601873260178685890502920415540778264375948743487374922301218660893413096196594054855768775528472652273210080149321177008669604581241477043864129792 (-934572250665336483/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929339304241454237168703231177777518701257883899586816753291036042526408884058385612492171004119593445095032601505462556921275417801233004026720851891082912050040361454985984889981477838374778211890048819093040666116134097599085600840999369605376 (-23496598179479509461/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2889784330062433778913107225439548794607930329756919245198976387311661411232238230437631501523795805371434117092024457848801974800371560834400457579880134480024471130509468916622824112000952551617188994220654725393907118413916362388105983044780293 (-1869541465118397211953/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2739112313121197743299136435269017824323922701843402658051681769185855135375791175338754997883241585002546432979856411337707126577696812255086460949973319061626166901055127247906458665108696301195511603046534606786764172102793947244234121263538438 (-940233210690533042007/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2878219961375172592956255653851077464532236780674316672624779829000846934256811052348517494188201754364034047400243227327782642027566363124613610003970047443322288458442637731772463367882745705005821186891461830126656847147839236247235950846836998 (-233512234513797597/62500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3180799896104620299072139330154039020170982037345408180846181031176718744771156742735063090050376284560828537820544548813310996471599411164656924950654698039060571852009316119172533108952984137340107340385487063797273771294163912059865445143056512 (-915885237843445089/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837528533533180230384713676064355783640798212314523665164330808581121509103552472904458307977624041905680353800955616234350393672894667603290027688278508523661303769196212909733873506844142097763383539217434993148586520788832582726935172609900808 (-940812717925432137/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198148376608433518825654853023326636633603054296556997171319357139818534223900732510363166558946401270976417875991726760554170353737308732718360914869970993254368416465382040287406708777063276879167495921628838839029225255165546523447139683876992 (-1854845033497139049951/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2919570272393313861563293083100769892585928127846255566107167551386388519831225275862951997304542600370908021159811501552176813517615215114070298134640955697764859199783825213424123003376947027044360429242304601314902412392510084685938239041601804 (-935508281459788368399/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2993561868500834056608754030306894199269882681280324759016512871532939460209108995846656257470494843813704003262027001321778384853272420753185124998356131446168657210532926797885033970968071436843673704072725275870535170127500178581298043651260685 (-1868455567040928057/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3170690587144952057867170146692199480909126664244866321373513630020555070926259970841351277115138813991208882085348272670066923519460925555719670854166226917639663748667512753290377688200030543923746622946867383512943919051806929269099795637399681 (-912974337046856271/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2836588864436771859259439307348771909844276223422899971542811416891593315343462451956463560815512416217298819801759616329243360867781201354688808389090744628597082511587036971850014977145677876736884747534337069568707752943642213058087803426865418 (-376212595426295403/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3220730727503430933694136826791028247907463964820374505168450236348059305549946829006082182456861080079337873403798180471724148320175158146824914116363000258939423117319511656645601987905878221026279310022791108323053018560736593467544835500109953 (-463691490453208851/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2797849680148524462735609483467445232160037000118658321492522878831359024381034624242246520873163245648564199686324448995582146631579668207306865050988344192505279338667943877002055345450056960933426913054168570626818720820851976253111638081569030 (-926340756879663339/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 11 1932322098898479115430311355617636851399570767752664717052174512588656897327565582704673265590507760079401602011566187403433579627714170007065942555219306691969308066064 (-29341505006350854771/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2746358256867503557808660508521542122228253337623132900988302575134580097439532931286619117170025309567535548262577120927274612224380158695043568511477947365741109224935893778477287143409519009024707951226631629869120331366409251799727380551454993 (-235002237863271258747/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3016312326290947618225716312750502290612499014873903677395661910133513905733201301153651702084717007493094448114949844787742815756637899084866770230561513696295662355064595896495074746729555009480530013600294026649625174325557741397472921686130818 (-1876494442639844994363/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1650771835048133297174578303275140707083765350748311340434008653608822706545703694756508848168127382444683820483127252748843482072106966762939106777419505323886463844626 (-235023929316667440537/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 18810940177149840634684415775830864492901073303838590822013755678683154375899558921089700134930424617883446475279910710573409924885354704643285214181749031619661099794004430426527675943931055800484116 (-1165198234890764961/312500000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2889883725152574505966763625849433405540990931346137331596352373899000836271429571386751020276217912970647549708999508823981759891384494408247905927091732288861083959428386738677692912838642821538290096895235184352231479782707152589964207805731088 (-467912624292571317531/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923281908020878776037480053789054075432299636474827180984336224671743205840373670450519822470570172463882748035286215341616838571968109529259312356052688003204722470472455129744408176623109795779236708106125012601905591335515441911155913469624595 (-932136332567326287/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1640789352072931466609054795714424424430125212488699889774223949323723156662404404062216173732023301542831767776955290302511608126470347177782092426593253921770941259350836051900447955623059083705019274256689023032473176440872012281707750680854802 (-233152024316463356169/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1215020872140068978966941319100366226509958673145564079493952332238391191910154349504127787504774071654767015704851287126188254324947528850521119118831517762923873747889591832302300301084064299696216079639410811737165037274208285221852909320630545 (-1877183198012508212511/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889824129773580687667104143114231509245979587890684045383000319369048748198198801459035424906191315898511727100824066009515464474251194537397169109901640602272048563184731152297433793613350651581314931872737429806823510726052394005434465825751318 (-5852620635679596867/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2934545616979238761696258118181434691271128407642235601251543645749843042694660715663085716362971622842983509300992300589945237259625041087094803623781490243284810472182312442259591634734276775949161176054265104717112803139582612823688721150673175 (-116530529464560891/31250000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1616963650908585225764970293323465680395383804467885074698333642537089017326391618285132401666266970323978301664019043360496264276284314873120208397268856727939132410781382243066841255556089861848290157319119900494935174978707286887392757115986050 (-37301555445931423341/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270790972744764642236291929979014439608073663159665842275715423958813973568091004648072667506474673837195821461383585927935725691479595000347974500128422819820877408711260788907428145816181869755997975905105479210034243418542930549232288461181207 (-94112855252234877501/25000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2632751127465507803186148041331193232468401064979084099367272212197159495290315090380697507139536018467893656435536208008839511481926048850800758826202212943037573972320642422079310923417931433301783323273286970879829968923487635959013596079227158 (-470621106783489951/125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2742766749687455285772837000481225546956663948282494710624538418736414306058515848385831958182285257889318023543567755224722140158303952949004825319044372593904244806618368231691869187052210046567248003382428675785448241051952025558661397785510167 (-116053727851982829/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 7449362631090374447674145579019940834214526643604362194920511247951512006691140311229141482829993390546674244853978239248452872729802111042107940558606947396560383933046452275180580994 (-232629353234832827919/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 882302892661367874196377753579570911692935410552420241342429448209440710876456289621712637532095062584051562219961815543464932474111334898507021357570717281401911814003491936501854521790536174586961817248094025439878415126632786659611461720703105 (-36988755083222384379/10000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3131304162658882340492132336036133560132637691171911531331920610625345063074065071850954540755637339975652716263767600741363712193593236680406434989539215467791952381958588937829628063807390648218808806387662284117630040251849140318109920439971971 (-234965499045480344301/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2590134857441580415834294152672112486549569079665445584906134664753050140152087781092968639980378831678763898758135161912887033163284843278240711882774013583596854133421291664567614395246714051128341153814441179478507846419931480517430699474125078 (-11695661605721738973/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1059522202532820770591424250631922717075613190147383477769510105122081458642996533162503860711653963868553539680891417889769092519887042122825436440993639155443362841155670233910889635571107258492129229861507067000906177316007955506703882980774167 (-46735952630777771559/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3005034057097946954288635585260968009526366261736359792033112868849783615319792426638137607288811357513782980769589275375774020308598876657315758713380448094168307833223191090131339913731651584807694612596535350260826378861775279322167589918982275 (-466087466309257341873/125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2638928053054179755030039186663850545973249020153769268756064536078627595720740866375673068062825660995099652949083018200930505338565582895974610880180685199114048473910786286094173192943920743281869940882567179899589077115774313918641161587413121 (-920805262300310421957/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3220608984146167493776433383796161113921522515839321716284755007187606012786324676151451655472022093548782755429238866387967906042350830784189595482876030212813776206889938247071508804033100998582734078523341250933775229290972205920112633229475970 (-375904646004902160249/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2591484296862435393728444835858051258869019656930512112580198774023734434002698163493042094674721451188955558835303970075353825719991253669507373845543994121172775159441356518398139634451463929640500847454757659770664732045177764632478420769038466 (-937958407472348081559/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1236935926700081806848199689918561092009265160006929875256455688219658367521769718832535099259851620240126523892782227083401506421337217128019283180030295584854228580534637838577619089786054228540432293841358934258408755574912373931029210423677058 (-469537703402776014651/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2804785561223700050075643036873509358009419346735395897556047720337045367013282309269740900540890065665117136143034770583722059141432231236126978322268891703279224228936172625743317221454456726859922767490178562482092256188649757617399540982837377 (-1846800547117275831267/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 2257278403623643562221364406231675446564675919478055100342871271667521645864983695443189420065763506232809906075372438717482090500863300063418881575208377687178519413005 (-233034790270535161929/62500000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤182) (j : Fin n) :
    Fin 182 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough182 : ∀ j : Fin 54,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h182 : j.val<182
  · let offset : Fin 54 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough182 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2922146965079926241172041092189166621847760025032830435754682650202283312609247406130757113981295438601873260178685890502920415540778264375948743487374922301218660893413096196594054855768775528472652273210080149321177008669604581241477043864129792 (-934572250665336483/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2929339304241454237168703231177777518701257883899586816753291036042526408884058385612492171004119593445095032601505462556921275417801233004026720851891082912050040361454985984889981477838374778211890048819093040666116134097599085600840999369605376 (-23496598179479509461/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2889784330062433778913107225439548794607930329756919245198976387311661411232238230437631501523795805371434117092024457848801974800371560834400457579880134480024471130509468916622824112000952551617188994220654725393907118413916362388105983044780293 (-1869541465118397211953/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2739112313121197743299136435269017824323922701843402658051681769185855135375791175338754997883241585002546432979856411337707126577696812255086460949973319061626166901055127247906458665108696301195511603046534606786764172102793947244234121263538438 (-940233210690533042007/250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 182 31 4 :=
  .leaf (decodeClippedLeaf 16 2878219961375172592956255653851077464532236780674316672624779829000846934256811052348517494188201754364034047400243227327782642027566363124613610003970047443322288458442637731772463367882745705005821186891461830126656847147839236247235950846836998 (-233512234513797597/62500000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3180799896104620299072139330154039020170982037345408180846181031176718744771156742735063090050376284560828537820544548813310996471599411164656924950654698039060571852009316119172533108952984137340107340385487063797273771294163912059865445143056512 (-915885237843445089/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2837528533533180230384713676064355783640798212314523665164330808581121509103552472904458307977624041905680353800955616234350393672894667603290027688278508523661303769196212909733873506844142097763383539217434993148586520788832582726935172609900808 (-940812717925432137/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198148376608433518825654853023326636633603054296556997171319357139818534223900732510363166558946401270976417875991726760554170353737308732718360914869970993254368416465382040287406708777063276879167495921628838839029225255165546523447139683876992 (-1854845033497139049951/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2919570272393313861563293083100769892585928127846255566107167551386388519831225275862951997304542600370908021159811501552176813517615215114070298134640955697764859199783825213424123003376947027044360429242304601314902412392510084685938239041601804 (-935508281459788368399/250000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 182 31 4 :=
  .leaf (decodeClippedLeaf 16 2993561868500834056608754030306894199269882681280324759016512871532939460209108995846656257470494843813704003262027001321778384853272420753185124998356131446168657210532926797885033970968071436843673704072725275870535170127500178581298043651260685 (-1868455567040928057/500000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3170690587144952057867170146692199480909126664244866321373513630020555070926259970841351277115138813991208882085348272670066923519460925555719670854166226917639663748667512753290377688200030543923746622946867383512943919051806929269099795637399681 (-912974337046856271/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2836588864436771859259439307348771909844276223422899971542811416891593315343462451956463560815512416217298819801759616329243360867781201354688808389090744628597082511587036971850014977145677876736884747534337069568707752943642213058087803426865418 (-376212595426295403/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3220730727503430933694136826791028247907463964820374505168450236348059305549946829006082182456861080079337873403798180471724148320175158146824914116363000258939423117319511656645601987905878221026279310022791108323053018560736593467544835500109953 (-463691490453208851/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2797849680148524462735609483467445232160037000118658321492522878831359024381034624242246520873163245648564199686324448995582146631579668207306865050988344192505279338667943877002055345450056960933426913054168570626818720820851976253111638081569030 (-926340756879663339/250000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 11 1932322098898479115430311355617636851399570767752664717052174512588656897327565582704673265590507760079401602011566187403433579627714170007065942555219306691969308066064 (-29341505006350854771/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2746358256867503557808660508521542122228253337623132900988302575134580097439532931286619117170025309567535548262577120927274612224380158695043568511477947365741109224935893778477287143409519009024707951226631629869120331366409251799727380551454993 (-235002237863271258747/62500000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 182 31 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3016312326290947618225716312750502290612499014873903677395661910133513905733201301153651702084717007493094448114949844787742815756637899084866770230561513696295662355064595896495074746729555009480530013600294026649625174325557741397472921686130818 (-1876494442639844994363/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1650771835048133297174578303275140707083765350748311340434008653608822706545703694756508848168127382444683820483127252748843482072106966762939106777419505323886463844626 (-235023929316667440537/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 18810940177149840634684415775830864492901073303838590822013755678683154375899558921089700134930424617883446475279910710573409924885354704643285214181749031619661099794004430426527675943931055800484116 (-1165198234890764961/312500000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 false packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2889883725152574505966763625849433405540990931346137331596352373899000836271429571386751020276217912970647549708999508823981759891384494408247905927091732288861083959428386738677692912838642821538290096895235184352231479782707152589964207805731088 (-467912624292571317531/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923281908020878776037480053789054075432299636474827180984336224671743205840373670450519822470570172463882748035286215341616838571968109529259312356052688003204722470472455129744408176623109795779236708106125012601905591335515441911155913469624595 (-932136332567326287/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1640789352072931466609054795714424424430125212488699889774223949323723156662404404062216173732023301542831767776955290302511608126470347177782092426593253921770941259350836051900447955623059083705019274256689023032473176440872012281707750680854802 (-233152024316463356169/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1215020872140068978966941319100366226509958673145564079493952332238391191910154349504127787504774071654767015704851287126188254324947528850521119118831517762923873747889591832302300301084064299696216079639410811737165037274208285221852909320630545 (-1877183198012508212511/500000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2889824129773580687667104143114231509245979587890684045383000319369048748198198801459035424906191315898511727100824066009515464474251194537397169109901640602272048563184731152297433793613350651581314931872737429806823510726052394005434465825751318 (-5852620635679596867/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2934545616979238761696258118181434691271128407642235601251543645749843042694660715663085716362971622842983509300992300589945237259625041087094803623781490243284810472182312442259591634734276775949161176054265104717112803139582612823688721150673175 (-116530529464560891/31250000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1616963650908585225764970293323465680395383804467885074698333642537089017326391618285132401666266970323978301664019043360496264276284314873120208397268856727939132410781382243066841255556089861848290157319119900494935174978707286887392757115986050 (-37301555445931423341/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270790972744764642236291929979014439608073663159665842275715423958813973568091004648072667506474673837195821461383585927935725691479595000347974500128422819820877408711260788907428145816181869755997975905105479210034243418542930549232288461181207 (-94112855252234877501/25000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2632751127465507803186148041331193232468401064979084099367272212197159495290315090380697507139536018467893656435536208008839511481926048850800758826202212943037573972320642422079310923417931433301783323273286970879829968923487635959013596079227158 (-470621106783489951/125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2742766749687455285772837000481225546956663948282494710624538418736414306058515848385831958182285257889318023543567755224722140158303952949004825319044372593904244806618368231691869187052210046567248003382428675785448241051952025558661397785510167 (-116053727851982829/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 7449362631090374447674145579019940834214526643604362194920511247951512006691140311229141482829993390546674244853978239248452872729802111042107940558606947396560383933046452275180580994 (-232629353234832827919/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 882302892661367874196377753579570911692935410552420241342429448209440710876456289621712637532095062584051562219961815543464932474111334898507021357570717281401911814003491936501854521790536174586961817248094025439878415126632786659611461720703105 (-36988755083222384379/10000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 true packedTree12_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3131304162658882340492132336036133560132637691171911531331920610625345063074065071850954540755637339975652716263767600741363712193593236680406434989539215467791952381958588937829628063807390648218808806387662284117630040251849140318109920439971971 (-234965499045480344301/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2590134857441580415834294152672112486549569079665445584906134664753050140152087781092968639980378831678763898758135161912887033163284843278240711882774013583596854133421291664567614395246714051128341153814441179478507846419931480517430699474125078 (-11695661605721738973/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1059522202532820770591424250631922717075613190147383477769510105122081458642996533162503860711653963868553539680891417889769092519887042122825436440993639155443362841155670233910889635571107258492129229861507067000906177316007955506703882980774167 (-46735952630777771559/12500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3005034057097946954288635585260968009526366261736359792033112868849783615319792426638137607288811357513782980769589275375774020308598876657315758713380448094168307833223191090131339913731651584807694612596535350260826378861775279322167589918982275 (-466087466309257341873/125000000000000000000:ℚ) true))

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false packedTree7_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 182 31 4 :=
  .leaf (decodeClippedLeaf 16 2638928053054179755030039186663850545973249020153769268756064536078627595720740866375673068062825660995099652949083018200930505338565582895974610880180685199114048473910786286094173192943920743281869940882567179899589077115774313918641161587413121 (-920805262300310421957/250000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3220608984146167493776433383796161113921522515839321716284755007187606012786324676151451655472022093548782755429238866387967906042350830784189595482876030212813776206889938247071508804033100998582734078523341250933775229290972205920112633229475970 (-375904646004902160249/100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2591484296862435393728444835858051258869019656930512112580198774023734434002698163493042094674721451188955558835303970075353825719991253669507373845543994121172775159441356518398139634451463929640500847454757659770664732045177764632478420769038466 (-937958407472348081559/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1236935926700081806848199689918561092009265160006929875256455688219658367521769718832535099259851620240126523892782227083401506421337217128019283180030295584854228580534637838577619089786054228540432293841358934258408755574912373931029210423677058 (-469537703402776014651/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2804785561223700050075643036873509358009419346735395897556047720337045367013282309269740900540890065665117136143034770583722059141432231236126978322268891703279224228936172625743317221454456726859922767490178562482092256188649757617399540982837377 (-1846800547117275831267/500000000000000000000:ℚ) true))

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 false packedTree20_packet1 packedTree21_packet1

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree21OK_packet1⟩

private def packedTree23_packet1 : ClippedChartTree 182 31 4 :=
  .leaf (decodeClippedLeaf 11 2257278403623643562221364406231675446564675919478055100342871271667521645864983695443189420065763506232809906075372438717482090500863300063418881575208377687178519413005 (-233034790270535161929/62500000000000000000:ℚ) true)

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 182 31 4 :=
  .split 0 true packedTree19_packet1 packedTree24_packet1

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree24OK_packet1⟩

private def packedTree26_packet1 : ClippedChartTree 182 31 4 :=
  .split 1 false packedTree6_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree25OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree26_packet1 from rfl]
  exact packedTree26OK_packet1

private theorem numeric310Collision31S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Collision31S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision31S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_31 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 31).1 (representativePattern 31).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 31 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,true],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision31S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]]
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
      (representativePattern 10).1 (representativePattern 10).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 31).1 (representativePattern 31).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_10, @HlawkaSchatten.MiddlePrimal.exclude_collision310_31⟩

#print axioms solution
