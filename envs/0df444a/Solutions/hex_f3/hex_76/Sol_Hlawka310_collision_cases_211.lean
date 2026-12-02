-- Prove2me | solution 1 for Hlawka310.collision_cases_211
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:24:52.097089+00:00
-- url     : https://prove2.me/submissions/ca6b11fa-e4fb-4b58-ad94-34757e8f9c2d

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

private def supportWords : Array ℕ := #[622949458018835630938781586282940378986325506089887043461804408025642705750147544623105317595802714692855025095314231400553861555151065707833701305582834389174446068860358459731587867607903960647229365951816776900942137638343535846223393378698207346699566705484468386994048911790954648854881925885754846001757287959921408424943487022226720943603735758632007660165232947249561381784609553796451297553693456091405654,
  619003095083642142234577982280435167409007734564784110361966211190389180377022563168227393442715551198667084481857280213018044434718893572565210796986542135346693142111157573497625502936196663009674672085093276418426221372506796425764640579105102348806167364238626974897902252532136155135862116430719785038713380290058036653618539730981044937374233717070982255572561014228093173268126579388393363128813420397886526,
  566060924048531394869105217718580040335547780821233894329938195730243293606375226716886823972530430327007554564503583388313762756396489472472135376378609050086731337020408913458492880229066719030466481082842993265702591988929090515044780380102505103181383162757193663295039909691007451726027782281789320298253046324920585277313272367493785361612240531367080254444531779516109929971020092473473071437014602969243799,
  626171860538622139743484371283674808545671705170675003999408919425161360663104703301147530294084416630102750178697053274451144338248883188289541591882469734550051293987066315776389846161835347318977732302377734706558901644048191572687224997698473044889124620998701600420536927225271408764169597713111198930562111653870447396693119978990265282364638390240562659972867421626844385557223725159997870595292522811627779,
  459970351937228930525281872513858387628887424716481690229174956563518566652764026726141475907793513875277166565351676314178748483509709964211498207447066776472476356116094817512901459725270467132311621167235123103080047244527121426495479939833013234170020540189169155729850844956488883456472699604558495641874413173343320691520309028307071405611013144297334228847639168478384364047281943076013032574034243161666010,
  607916134618243360965999059427524807916119861739781148544385372449700566104956506824007810088652295025275087255550031912709510128652293402023134157603437184973210199080807448306232182852214242371126625532137103358559544278928785459660101403172466913150165253159030365007868962234056104619031490643284872330400705621217129593256894201781180612903325831037027776811195904442048231448976128135219223349173475070328761,
  742391760656057412922574127212568132892501652908225235788411652208626017920070694980183750153324591866441729612254870234820149831064900738494842852744883428812362703195774913742474222609995436554156924213599557940042973884301491301285590355818896610660517993766792779629226800207274606549054554978943813062273356300017098654216069592606597863677895028592211690984096437689509393004424501930400927270122296902011287,
  662835606842447802235635795728632509614377355434974220154444939154042156880371071827573507673928937769205143527261972077279023188973329836785833349798097313062482989582956873607717721142012905526383070185771804363121908697503351550953297591307920325950217162866990619604723955492682548270876954925124010960499840355243603331166515351225971699283005923822566240411776685783770653737514263802548176976987888860605225,
  614183186732601842267011303435728258808153340700559437354726202189924095003440161445104041145798240457068222102960273831142050344855103569567553070455307694782385701671785473613136379199635767808291708448703976586344396242637140217002455164589876614105791404431725126524591033515055902009920703611144958200721898861200344126818516439113771278855455118506172110889683483669216250536362105669834324025137127607109921,
  458279667589364600335966836408969145830428661841786676033504959408629584569021913681318769889268366679989176526033801790253069034263875504358841494849166217341274860192665389759817803110652594280120784722017755388797958304489282261484480916889130516191922791956954706246737468476432048609628169038559049324119468050602467463509785114840544771505700294306995746762100538879869365624857743268263688641761288611917104,
  614138263593396078207830171135288358443679639546042054751538370576666962344179173354885029303016955433789328236413938810781756548403232741582015236010042743117149644881515366737786764521150908138789778459636475711111466671485077113005388996413488545177969883454260683936809407263258602145832632400388410972239229449693953607235820597795120982457238863955680872149382202974042898168932255248787614071348421892691735,
  614230144427668116151403237749466179279098195820873339726486517668055223492534831408051009144298131829170666713320365084481594917569134814334823582935140828354775108817355151001405776698331779375177132685655006556388494844858409849285347218802651030349789355844510837065470617313114261011875635732297318206722572516625105136285863091698643606707032626402280280711226574777952319655307131449739891683274297557621712,
  682195070764572121149981077308789791372079545321086430624416755249637747657886449426305778842753180105203725833114768426842378490883703142189614354981671767179799307363765142404447865166545695317676613703460754520590741804110262539192544127281454936919678363637256402933146231996547662863551655944314386694304386918760089022493336636430168672743249834813260480474504016043652843146188859992881591229306205851887270,
  614008846111828038858473958220556496296439603325066721154221057289098187679806724239500814667233198438934136636304376884389898660023489335499291172598906628733130972441709386154425103960862605599323676266018544725924210038856732688583200761120265714535220758201256439716328874487987720120463547857004409025235530968754082773828750339821633940925895227967790037405499873720867567821209001582590373226201714427605374,
  335326462060490514737658683831922962552975665474905827035353882477927075216048964371795174884497612275299010652454890905964560433720206502189370509320317886642944242792223859158211106955370040544154209187579455184921756953032377383281451660794928475489707670592694268996327640550297656869502106616790216997808883959248318159072125292901121380392412348617720791368156363388752572071114320038942913678358472544360453,
  790701229040475111954176756684486599077278742589451299306855751120304207429630373559565365940503769417128701793426028019469574891562944788332893236203041853727648680125716218333925994295410087897685796644531176868380623187677108721931038820007882796653538489215684335667474426835397721809298993150977384867157439433574240815994703399612985031828163608216604082321317236328101510592637395552544639160712971702314579,
  767738881675621991334697074599567331243172167705448120785989719200168868161839736231733071983658630191012027765378175979604928403617433372452707843697309992105800250575180854199407087554430997795203662262020323760315619597453900703307812415254679854713527932966406317147384403256960210827676514974399284589467533278084095628381520638448147550219543559188990589739963750496346341038190183591013668344835020470781512,
  344198840581783477754302728970995101398550012873942660342085279168559534430380027275160790461711605642403926073306650785098548137420486925068857238421855195175083842901846417431819937892723290989558343889386273826669274168534435019862082739492928808676334384135159675748458236426003093764962422928625961133694768145703644176811106966376441335276395100126717628652510712364546399078579923653857544837200715603880864,
  834335905644557019616593594060134362099964687180146337636861398604711369988139119319730701048034035369724050336460674483675792828785084288406989543148179500973495804409422227714934081472366166967993384727925518294208812053817591472244626182170864106363979164322044107243339369425611143325688620515838565813395748308226377702572499759273687070976395880273826201165537693364542973949071637172415567811838197537905426,
  863472011685130015550245773965571095540785115338449849228702214997069534906582963258229635005136263326590261525241692631443089826997815265475050563001644872120668860285399068259219850901238974673662493415468287853204996752017896287208915421344197787496750240069186388684032468526839040939666996048095372859415741971803867601304582479054020396640035525965483991954632956705201678539060913159068095554257647246749911,
  301073280297523229225536103361149738723101376895498917488733286084381624242721779284244127969716526076629830810553684142228034203143062683886435685459009854026253787684602082266778999272519180149166788084327960805833885527692986666862079796059951826207041100160198893459952988400591278368091402655797461032600961305915246811927577774581234309378585713880006125651042707811809897388025387826941214604750252007862812,
  473474683362947612289547875127154900470592902618637396802444716822367891112412296755495369593158884217136490989552690509683359182488291518792514681565040328202851432282077969155223659529874386498623526519677141220430181633301259328123274664579685469081367023494485615617742009846313415209346389606267008838177246138183194376663910953262751858012210298015968842497940556171448012817356248163018343920450917928314545,
  461941256602616840922843748842566198849144096596279670926547675107755399729921753069429625652131799295079082699042339874513186740424039604888325986828488031767212572430412769809240995873872486048788472207846091051773784924501862052861216918381260189406811427770769326101762276823095524104060663365931221742484507257108643501068431947811594564506393486900400417839516525491080099892369779549608488026308669155110642,
  878603426242644302276074976229750052389165128491730178884725760030647777141186514834936643588973483579507133296270431898464265080758555405909795665463992908485313353821724639674584162750896305673564679509473719795271874031612246838747941064194771290625992498959063395062951833368898745094237350899233109038446179877713638507726076218803455895245339794723506228832687006390451569197189716169732164037407515459167701,
  569797202732429725803084348728998209885524308586047029261835668761032073874310604663351721520738686445108855989472431544568635604428863423514379871623775117281358067974587095031500831290023393184375708774226399033619188336789935475609918785585951328241853100152889578320190253652348282415649400161958038070527547661578498634892128861665541594339973315728745288457334527642717561969639898179665636155867918653986801,
  291451871210097184360075743240497969232028786545951799391771964693386764990187001412256370215493520258639707974323353388559146382720185180585175710599580631595548507423598150297525006875328977986423527750317246844326694452497033632453183194762472502818605127625562265364408754044977712036582787267791110778764739853476706996098928164946709281908939165288073701046032606614980821187389281557327559941685842462810256,
  304856311174057412054097622351543989894946936601506884099362760462061590070858445751863069174593142025125290432198812703883539532474604370505553704117434906518695626273781359833553797649531131950040909919841825158134050928164741973872835916189580509447796467468685637021992039965434403535528977493955132827789293053546115812249400535446670800590744651398103358363232472920227806530205119037425324531293435515294333,
  3348950158151954646123821278865976702719264318115360716442781617595765096514120880830350655863696992953217662369395614804556373444611118653025059160318066925407275931614554870943282871134737085064240651896568574886580536869096269471422511168618574232273435161]

private def model : ClippedChartReplay 64 442 35 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 442 35 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 949590894227745343831059721550670078277678651869206839348720464367066214841867711957097495117714243162817386959577803495955605595386139970863071838238482970215219420486982137548087146866911293267706849328223014043135116921046625482956268174737664 (-188297480694430034997/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 805471451719519633550981374696563900341568122895094786769134716684602037033580892618133558789233223463150215017265767709773857679662942259964713471837465506256742798559624133157891431091971097790070926559371366064111007636875916181101456127852800 (-1503463623222518859/400000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 761652204169878986839719161555799932278610646045173995225054667356554612270145816593551778514607362738257754951345214173121755397851366093390597785809578538462873726028388232740291947218715575453827290998849563463299390379391536754634517800452352 (-23536599903592940481/6250000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 699799676243554030978204203193680081376702537438075046500186977939847354366346151525045976995939062041895435987396675953889477890630760705505439064378249346908773517097007314061136927753327580887286873693922730709779034966897812543317467922751748 (-1866435181628633420121/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 598316976647319814761498712835495796620397486833138314525852278273083631894511692023903960832577732450871052258669645942808491276752224607909661641435781747555997518202752390316133013993132637190071576987107687616615986471075421593913264748413190 (-1871908778918371390401/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1173266469028522541133928868505099548232920613524028951773375435252974953792008029281239974966911822132637884255668940697453461305575498359503582235368425227579703495044452220443484617438893050356040276469088012138372301702422368159593920173879426 (-187538569928905693911/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 718789504128180439985177330393786559037103054342208859474950754334090693365368473046255202949248838666256848410972254887433418658039076596405383419568452580733989488462188123464056608405085621778778969606286013672690803554014020488417825489932418 (-1877865044508085216773/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 422991226593216885641256309626388471797994412729499388691469237258909180572515077373053350220301012506694140456964612685788067700237817997304315439950262871693409750936526383051001444758004852520812687143702048073460875263042547597583485062488324 (-1876165194467273273769/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 490852547166164962205036268077545428334951533362026593998520496503937082054393904488333965017015639825269464234617357302706500565424885908303758135432444161015000680321015081150609844633511034435823677291651506075815053614279001659802315540582666 (-374794374197230522131/100000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1613202239595156803773924444188865481769044755494494124845228158837340608756805642615891481722656401243731915346498200803612135685231047228652674004011217500031050524398036867958643935466441447328553115320697129259105084304748587831948110081716491 (-934145214263930972229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1104675131109831394479814998745247996512356760246322522349110606948775653453110809359672961586992884833639629414439836697330186733865008134187772299781732152122816090424233529933626501266822926454987372118451892155434724235974524763476726912565516 (-938537895754610949753/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2254973285095611028634728356852858711535535288425406291751958048996857884620469741577027275187479499137818765886292789518893508760734832191506097454902921838798295459580267207272675039690714044499410346282154495108537909806046172935622648796041346 (-928728821718500349/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 537562587347909921297450299821153939021938956040031429278831988529082059125636443168477806475003597465408104648740466913416841795594443270780430635222690325871730933348603476952741706846813123623696152156538667115271119093027173363170816686514306 (-234199422229431832893/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 382727280989007528422319712735835695422583572626195763500594246413506937029843200761329768858759581155876789096183396188621504461228564238473244459826563750860744504143441706963281407453581720910870500646993238728082391859768349496175143795679494 (-1874494499866384998087/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 464583383369207134388323843062992430633148795230734624356069980969154325627322652382671634926110456278795319847880657250685771747024672431809510140253592386187110298635515542935036474429503037463505128176894618784050686391805452062562054352449796 (-938182537937281204719/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 413509622632838097287784697167516621843613519349932133161621880847267358912716732780469989601091933915249833021131403137434644992983401387495600286540111279789401963964358795938632652221478939382588967719930319929793319438452416855781567047799046 (-375219016461410859693/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 278437581738913837242652952230299415484826468046031189146854036038487902834553513027672698883963240670121967153286836178826695476855614708099549551527688609965549843286787260246535373331236185064648971214092730381609739625977479736017905501765903 (-14833559763080043729/4000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1004082116548690203658772058388228082272464563225136889347650065645179884863387639199737675863428406074155345758099743910060598765503327949066990121454872617541214036884199738057051086028959891420539447526956536309977876776269965875367387870515467 (-1882591691768968469109/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 529077981779903831728293810642261779889014839430737143636866352245121795242251912376619456383548929060062511406288260430609119933310533026704092231749375063304441551452999782632965796129085667809194364059388070070174150968928817893607449493242124 (-376516461863465732469/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1375122373131995361128324420377158219126918239506878925541077787829606311527052281128080652560696847047419783933386777930916531681837232652494356854079240130410442690586142469170381916877089475447741317214977375036971541164675876438339808549662849 (-90811715920520553429/25000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 349688207163617236539368059342524461570466418720934078467333581222615919109944284529205258153726547635008276144291197568778624398540489422298439509671090016119039199915535168265346774391659685170565156078583988804236332408682359047526423454638340 (-188280715363196639289/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 672482383927928174388508156987944473973261385072363505099751935643823092535785387485533194985089376403734880947406313998834569075095804059989565066086265987828601770882126271770654859232607240119660023185700963185510202987636502810074242935177482 (-1875336351516006711333/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 977294723005026906792458358123056555665924390330222766833298509778550747109869326209660308936053635247764107445275999731986853409934749226303883753752143199814955438561134444440767458445208644150173021535173685539240461829658463996130868502655247 (-75028306083271841091/20000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 385464110209734200917762196220626655806525354583961569185068261451147883958714342313306494101800465319872389134489348331882729771874239806959701079157012491446119330603911737381500812254926110022922998583356582097589976847348029343223047693365523 (-235375691892968295381/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 556737504726910957560448636975468286521566713993611497056106958471718499125158152164086686447495993993496986865978762673366281795843007998551580729888418515037851237921597657405733384067107352263699492171018210284798102657189016805942291192410380 (-234735135927903168207/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1294555750136616584292270799289534964119655064901267899100257880052331685991803249317834849266395341334741270858973774847339669414764992284013759103909763463594583674863537998659639829991008525379749603412737080316053627882331841129425900115230988 (-461935805515224969/125000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 849608836489016413909797052302868211883088458947176958764849844489974159599862522204096647708330391634585521759544376668221288285222243958526106387384302457496863589014322157843691289246693099898971508595304647245603475872798078542964419211464835 (-57038264309940698607/15625000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3088392155776083925130471200060184488627780501151992884523301240438213800094999890170468519062127976414216679368186294481053537856847643919187777132956828801451526502576695048414241161648628613037383471001053002938252703395823119922641636979785858 (-1849177231384674929367/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2920806563944260283723189001478710191804096560536108734328895979078588334512512849045295990008039550462998604646704864678593690995142299856852733463724240202711975631445862888157494748685287240042561475686405085480534742830700603353788370435117186 (-1882629718144913037/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2750610027711061992344461625038551196659460771381328766660374014125497004750806220243996610880785561246166638048625373118623380709038814230416123766195016551867934425107958455345740806047288102814787176380219218862951356123027967780108610628722818 (-370990348436406591/100000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3191577465135732448911716026524750729067930225261671085086079662139583463418584806892591311972874248037490047991157465061152369250421222330579257464490445169830381395223779211992616914158604041903885828068811804581389243878477054184457625305743489 (-57436784866028287839/15625000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2212724511226502256261854833420302073885651939705485806218751746597915672603413527872252963427577941358382096155288878665594423626279751097864281561764321745551816030939399442078259821931883478763646947650366063651808625709255137397294505867812994 (-1873293302920381189983/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2197394173012821357432732989887918835279455809174241579574711054722281918379534390276671762541676949910719398825891752456546273925442669579778017754392988740234196857437479877292628958040807331768741571907082122390627653518336003734772652160434432 (-940633222939545402459/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2386765418249569357401561992582967467448496111483428460126708061619666468354652874038162977444073576034352653111639406081527853623932213815376211882162517298732043348161207188108396745991510953709334704113351120277356233605445372383444160579375233 (-1850099832980721111/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2310400608083365812658919692524294314232076463436592168590745243602913694561654668809864948339148814600258837016433524139718480870552669712151699580554675225674289500381102645951345790885754241828130796461453580978696556038526882069919207608365185 (-1796701327418448717/500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2928014374983026913488526101039006207894253557383792719220442335874045425925050249239341713684301476020942879019068488624946945249514290989100389044773614223750191673736201528863458479112355404787396498660023910887095348092691161120781159521865858 (-465538350596047636209/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406689847428366402522243931993052287569563352722906966825780364404092540513357124183161277374712813495061475757968184327104559948236921903812624341791414753163752565818862888183538227590469269847186335940310260265536862529473672182631806101393538 (-940243380424265022267/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111366955786160289139928685661106630876505985973935778775361501736670979582379636370694153480136026268908156166170983231841668261322888112461313235035207498918973718325986825081545108817221777948613971442987703355495034374967832673652324623564930 (-929534403013016724483/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2455862118730865472749657303997654964990532181046575407741582172570603626427676673068645265420878751478080168093923344925158270532035923339063704693857940388209419695984697632259243310755777612718064693269706358943402339490078042710548104020488322 (-928061910610659279/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2244177978104230032382882483312130758525786724930808337943118018569665273693430517241765736992476652124601766029724813320090149187505604857014151974926252547960960054256158448420492972928927093826392741768348882665949192714983418180005435410395266 (-301064319465382047/80000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1359953916596831656444174836116548169915960689572268714821435506767129692673696954002437406531776186072562621550282422977240890104079614505127494157590149587004533404835880222657264319878424833183830172529950474548990890455886918765971442441834626 (-936942393730847245761/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1304110545974168605723864592991412446212801654571422682483141103526007340209141642767571070154815361209541498528428349169751019908893690832379491156079546951238496211993323213206802444895340356615104404359268264684440104835793646486156858796699778 (-231733763799106526523/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1981897256524078538583954670364306228103195863039584940830137288775790992929453911419015725576155363161903418339499779052385802727670199705613252868516708128255450011750222767383008765220253197102372652400510897025741454059274091368578859548532866 (-941018597607634073967/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1103033340931185423636527970039516644610374459116745398872982471536303905029183895418765215531587238442076734248583339137359594692414840136948759184907439722111352244598060321874254319739722877567416329329561729403612158414455938080199961003901190 (-1881630666633445828017/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2350624936304949043279766324416099507645589315277183235339578577676995842523597328158048804286962397942567509355996608708711365884719870148537916582010128546102270755952503350810244349114631711328905510084488003730479423231536637809988953394188418 (-1856724711568991907/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590736448718077907436291624187773822768157590794733312979113188866317254921049685681977963227309035606663009175774970935054172827531394292361752156094982847609283288638251957432413751989250498712538776180213164732424025892099058124212406140985474 (-469619466508997862267/125000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1723716061473579011923908165392816758907229485235001620827834442704854126299030155461822759455928769898417456802898782153557794213727935124848889980240917234082792266029897404378843759750538351517521618945579791235799067681356799718684609038790786 (-58543628720729830731/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 419987077715753727558146857623107424411648361891837950998906266487453201807154036712131967751400777312391273430227494342648716797079949035098119015614057560456015377865127293228801111430676041629246974931054525997363300738702014237892169192775942 (-2913575706221320137/781250000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2337327404803766302038648052108166296219430411022836296995043555377019703463223219791298858909602485784370061990292954824900988765385432432056016091264360966362791286364165519421349549416104963476948106037321240021229578134588161850358772977160322 (-940587308300513073/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2494095159048567128863656142605954002301653240583752409999332410285996261123444626112907645365079076716845902703899318227478854550316875633367598120007005732278588051102283785731558029020520461823359169207727576174338571829723305765158089793347714 (-940971165145296849/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1399183981353836333647848206112992372523269538959956232200687597119583124326044178178896850504733524387224677101156374726948041468488453932999496940232410920471855425302445575048241559823934014258068320217364884523888066090091169899800738338046220 (-937073430738159215517/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1177972263932939268930001411542463040526053725893650085435159061080657094165020772695418733544469712350142951558322407996948572538571117587000896250222026046012645931734709479637289620424505704506793915957518524310885006040677127959338607459348610 (-369958438779682138449/100000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 1891989474622313391450325652769393784711098720483587712223141197563126689377292877936442774813705237805511547372437354898891134637377192186829224024428963688972701051021854443085207402302678637638777408763581426026894374913705145926648276809539714 (-2912091843639724611/781250000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1683125773866129495230333353513851244848043390140472192481328936383893710309507254152600190938061464866592626668620428965122420782023769201448942475245677649910741932278559762380875635979961179169224456498850568555883984799394820152326435349160066 (-1881423387315130370409/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1447714389475757715227190250873884187057716915768810116594026100211945526446022508698191105515757896122366176620405799603108946019880876335096316196002842850567208971341711157869402982272970240736927743433882456087877934275531352121312529102102788 (-940773563210973393831/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1563924284542673875265313497033289124224967562396610823078055536165809191323439629861429957096539379897678865376983929259644511700559511504207030417322212574399189136260717603989213568545586566247579910275839707106529858377919224081616256875614338 (-469246572992010571791/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1098704366983020551182343041742523924347518927374901160691594407397537790355848431365411366365481555803037030916758190626352011937209967583844334699621948493224899057116104575237856466433091286708178472508615882320282398397546254676889446054752386 (-235158300216453925251/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 781645307757340159576685013543227291722038689238972880896414625067844766208627538082922201881481330946496526133062756369082295839040918495825062315349373287818921815713862093262357332448609906986153149230016484393139720225508337697167697401245962 (-187185456211090476693/50000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1308940584741260392106055079870820620042214781528818855968142358029429332631501348760690049669630237868005131026652313656388389407056187036990555804711824008724688451098080351687340367519106230653355455870338526603543205433861604828340237866737924 (-1882811020431251385309/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1300169358740366128303747025664836123855687817324334772644806595463073908543625443375259099110650304221804417558772031045177047798156098836193063070194203446832192976929153414326490204424337933740878943041424214351226744168785306898919020324225290 (-186938397297445758489/50000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2457703975389428841640832673868265542568712205734298278454148718965802290237618598806628228774513641046315801443030823044735639417180994576795058052637681036065429600111080000498055041986770633862102181417375049455257374103826712393234636436385922 (-934729371125918440113/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1423930988527969471876195229416128769444932130746616688558801192875929563634326685378882621386582874865624062205828298744786889213111614736367815118070165691274414071368988006829524519333493235786384599028745322644610072732922514029060652978151696 (-235210216959948058299/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1323045779490625463763254315026868352556116922615351097405562057010713052264980345965191053161146993467552441557006182303421168904902455776556916335242656145154486505443908145856214720093068623273370000457390733910636831589542677843930838811336971 (-941352060667854506703/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 653588200375323588478243158295616396103090689312267735355578390602082065262211848584661581221272455562248925064844310481694664093324854764131613510871389605877492186095884690483713419345195072698340345804575565617029525337461814803324836150694160 (-1880110001162908097121/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1572127973955763543568147744487986429422310134030146801262451841924041792216353358841131142968255309971632608604920360653574187477556910648560468573191101625355862194570897407148326728341924358953994197582912784114672361853782570401072758948221058 (-1850335438939185543/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1017767252435715158392976545811984223203313278733981540874100697517287569846720655760280094272093783991376271828239110300143143957006890500843005295886047625958200098118207162136987973575276346907362462681477906338412604732081377231925850179235970 (-938790045308802698847/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1297163516812362918399883588599457114755670447457809557964570024094093609314591384032343993058457280497810113868098085457984660912305650521206139804562784532780765855309228563244368889282361334556098905040015076402664761437591869173395323543728259 (-936498056108775753/250000000000000000:ℚ) true))))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2614015439490341112316002375888558742970476199936028199893302009166109037462570288966279255279832883461342323398079032242980613974819993895193698422297277568210682875029222033125336912301901660253177241682659175202911758269198894042113075149688962 (-939728414725662527679/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2281124456293425116991061380246253351509805603807828767974825775696087123200513530003085305587861536621795138537415848203074907291577523063023333198709920052344590833313866343179459756597326078033509648743397220688503739068879387024999521046552706 (-186248451800428666119/50000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2303446389968499722613084623291088929432154108023081913669848905666198359118050969055636792091659605379518808020610433901854471304762645136133826498836947182996424102763772025897348033744734322155352095618915034234309710173104967489110064776028290 (-14569612824673257/3906250000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2329620117808887170242227101207322589897662218055201887755213909821862250944188514139774958300619384576969308079098640383807838417976984143732482668884320572077551611657862580991005238567224449784657081846620522815375186329831013309295187275911298 (-185962507473378898161/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029021338727015332224092575788550902185698479677024699873919855928063627640730688410535973375980864085807084056101006477829596935310309861574791623145214772304839683494698992090226202877254198830185138106937156798384695566407922282781378486198556 (-935648481626229979239/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2429605170944724480081203702396557555358641704270634931216964843288758564759819668624773984226314013869834314942421771046299331674506254564758379038354668152848588593080439342788544942211606844796300879137378379857164756463522518035990838552310048 (-2345869052714916993/625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2406595285718081396791802593267400182884923624154258469162196069630749622396251845867314648457044697298478384100934204601845021850919347754896313684075891455000942659514589215436194817134807799495656634962897666817066128184483614321928787564855576 (-939606407992171797/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1935331776811483709372344305883198528252933940521499608765601837128054555948815612314209997723546980995064078141555879743695805410509765704112469635425404148029812153523079238701745108866439165790001837613422867262476756278968384192729498908803201 (-1866960444127191483/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2372213857237172389536972029462446747918656407333252256070835613960097868766744205070389167064002358716873176807683064224692979224942625928360359884738722060464724493983323389100893907572963637967955280701638431209272772109630134162394942109360258 (-187249941822352043553/50000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1740151154234745416369709731938494238470642402796156661764683113154088779072046398759371419042917576871929333209894688058833242081278035549960910064507924325019263999506021448543800871945592151303575870610457753578142789511936100277296460078154011 (-931038767798632514301/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135609835952844964940162296136698155848448108448821382720476873474710019103867382268929428275391781123810193532705098911706566585325830735392679363097885504132745906481271086729845088908814426264669167574650633200555600105466043205740107320963356 (-469325648493197675817/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1314701540835817328189718048552749987678592097177212646745331457025349467779223376291065571650954742307798426800413316933917465330876874860798849964809627768747296184016466223288535005388253245509227760646686252159063838713410569091554121500577922 (-932496569474467219407/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858747521248416926776994148667577501480449989567190647436654820318802704120466915507870688541104837462274180066343902992591715936463945753504898254125849377452515492568520511378689138561387270570767616125407273503992336878831108554904236650823968 (-940139542380064393947/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1963642551183746216572088643378280384337752432484191657643115935124014095773625985563356928774523293031166800352365611190181286639806823318864470766264332044746573142782750495688371391929617208900521374364488323013303718150024464476278589282906242 (-75232611048283282827/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1447920420702961325731162444516099794084153093144065845011050167690933114684126264082982100963635529259619235337087648778977402943676163030460449435935715684605377923089055454242931176517508442434734975526866109468337909538736502367976545159094402 (-14886518681208216951/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 513461856635138302185004325189057319446275808554963433903024032771671494587737485277221901158195697430336116662559431551071449652134803742277634239150983881245589196533175381280558899013682626160352577538961278309259666142489817413454753880244508 (-730115390206766547/195312500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2105863224488345969403781174191314536257417315813657055832045368417437537980831517923461837516573949647900426432012456556732495011981247333384591952575983285436483921842989111375537147441379096257775992777758274180381128334548099975423064534843680 (-235325507020741699989/62500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1834484153496118505023033292821176012049000400353164713089973261595589670325584203083066099353233456436268213338150019558104096480220869190586211463269853723414299940254368097591307331591052610513958916351157238659441739437490185294455534650294552 (-467565688464250842159/125000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤442) (j : Fin n) :
    Fin 442 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough442 : ∀ j : Fin 58,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h442 : j.val<442
  · let offset : Fin 58 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough442 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 949590894227745343831059721550670078277678651869206839348720464367066214841867711957097495117714243162817386959577803495955605595386139970863071838238482970215219420486982137548087146866911293267706849328223014043135116921046625482956268174737664 (-188297480694430034997/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 805471451719519633550981374696563900341568122895094786769134716684602037033580892618133558789233223463150215017265767709773857679662942259964713471837465506256742798559624133157891431091971097790070926559371366064111007636875916181101456127852800 (-1503463623222518859/400000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 761652204169878986839719161555799932278610646045173995225054667356554612270145816593551778514607362738257754951345214173121755397851366093390597785809578538462873726028388232740291947218715575453827290998849563463299390379391536754634517800452352 (-23536599903592940481/6250000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 442 35 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 699799676243554030978204203193680081376702537438075046500186977939847354366346151525045976995939062041895435987396675953889477890630760705505439064378249346908773517097007314061136927753327580887286873693922730709779034966897812543317467922751748 (-1866435181628633420121/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 598316976647319814761498712835495796620397486833138314525852278273083631894511692023903960832577732450871052258669645942808491276752224607909661641435781747555997518202752390316133013993132637190071576987107687616615986471075421593913264748413190 (-1871908778918371390401/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1173266469028522541133928868505099548232920613524028951773375435252974953792008029281239974966911822132637884255668940697453461305575498359503582235368425227579703495044452220443484617438893050356040276469088012138372301702422368159593920173879426 (-187538569928905693911/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 718789504128180439985177330393786559037103054342208859474950754334090693365368473046255202949248838666256848410972254887433418658039076596405383419568452580733989488462188123464056608405085621778778969606286013672690803554014020488417825489932418 (-1877865044508085216773/500000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 422991226593216885641256309626388471797994412729499388691469237258909180572515077373053350220301012506694140456964612685788067700237817997304315439950262871693409750936526383051001444758004852520812687143702048073460875263042547597583485062488324 (-1876165194467273273769/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 490852547166164962205036268077545428334951533362026593998520496503937082054393904488333965017015639825269464234617357302706500565424885908303758135432444161015000680321015081150609844633511034435823677291651506075815053614279001659802315540582666 (-374794374197230522131/100000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1613202239595156803773924444188865481769044755494494124845228158837340608756805642615891481722656401243731915346498200803612135685231047228652674004011217500031050524398036867958643935466441447328553115320697129259105084304748587831948110081716491 (-934145214263930972229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1104675131109831394479814998745247996512356760246322522349110606948775653453110809359672961586992884833639629414439836697330186733865008134187772299781732152122816090424233529933626501266822926454987372118451892155434724235974524763476726912565516 (-938537895754610949753/250000000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2254973285095611028634728356852858711535535288425406291751958048996857884620469741577027275187479499137818765886292789518893508760734832191506097454902921838798295459580267207272675039690714044499410346282154495108537909806046172935622648796041346 (-928728821718500349/250000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 537562587347909921297450299821153939021938956040031429278831988529082059125636443168477806475003597465408104648740466913416841795594443270780430635222690325871730933348603476952741706846813123623696152156538667115271119093027173363170816686514306 (-234199422229431832893/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 382727280989007528422319712735835695422583572626195763500594246413506937029843200761329768858759581155876789096183396188621504461228564238473244459826563750860744504143441706963281407453581720910870500646993238728082391859768349496175143795679494 (-1874494499866384998087/500000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 464583383369207134388323843062992430633148795230734624356069980969154325627322652382671634926110456278795319847880657250685771747024672431809510140253592386187110298635515542935036474429503037463505128176894618784050686391805452062562054352449796 (-938182537937281204719/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 413509622632838097287784697167516621843613519349932133161621880847267358912716732780469989601091933915249833021131403137434644992983401387495600286540111279789401963964358795938632652221478939382588967719930319929793319438452416855781567047799046 (-375219016461410859693/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 278437581738913837242652952230299415484826468046031189146854036038487902834553513027672698883963240670121967153286836178826695476855614708099549551527688609965549843286787260246535373331236185064648971214092730381609739625977479736017905501765903 (-14833559763080043729/4000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1004082116548690203658772058388228082272464563225136889347650065645179884863387639199737675863428406074155345758099743910060598765503327949066990121454872617541214036884199738057051086028959891420539447526956536309977876776269965875367387870515467 (-1882591691768968469109/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 529077981779903831728293810642261779889014839430737143636866352245121795242251912376619456383548929060062511406288260430609119933310533026704092231749375063304441551452999782632965796129085667809194364059388070070174150968928817893607449493242124 (-376516461863465732469/100000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 1375122373131995361128324420377158219126918239506878925541077787829606311527052281128080652560696847047419783933386777930916531681837232652494356854079240130410442690586142469170381916877089475447741317214977375036971541164675876438339808549662849 (-90811715920520553429/25000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 349688207163617236539368059342524461570466418720934078467333581222615919109944284529205258153726547635008276144291197568778624398540489422298439509671090016119039199915535168265346774391659685170565156078583988804236332408682359047526423454638340 (-188280715363196639289/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 672482383927928174388508156987944473973261385072363505099751935643823092535785387485533194985089376403734880947406313998834569075095804059989565066086265987828601770882126271770654859232607240119660023185700963185510202987636502810074242935177482 (-1875336351516006711333/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 977294723005026906792458358123056555665924390330222766833298509778550747109869326209660308936053635247764107445275999731986853409934749226303883753752143199814955438561134444440767458445208644150173021535173685539240461829658463996130868502655247 (-75028306083271841091/20000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 385464110209734200917762196220626655806525354583961569185068261451147883958714342313306494101800465319872389134489348331882729771874239806959701079157012491446119330603911737381500812254926110022922998583356582097589976847348029343223047693365523 (-235375691892968295381/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 556737504726910957560448636975468286521566713993611497056106958471718499125158152164086686447495993993496986865978762673366281795843007998551580729888418515037851237921597657405733384067107352263699492171018210284798102657189016805942291192410380 (-234735135927903168207/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1294555750136616584292270799289534964119655064901267899100257880052331685991803249317834849266395341334741270858973774847339669414764992284013759103909763463594583674863537998659639829991008525379749603412737080316053627882331841129425900115230988 (-461935805515224969/125000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 849608836489016413909797052302868211883088458947176958764849844489974159599862522204096647708330391634585521759544376668221288285222243958526106387384302457496863589014322157843691289246693099898971508595304647245603475872798078542964419211464835 (-57038264309940698607/15625000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree14 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 442 35 4 :=
  .split 2 false packedTree7 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 442 35 4 :=
  .split 0 false packedTree0 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3088392155776083925130471200060184488627780501151992884523301240438213800094999890170468519062127976414216679368186294481053537856847643919187777132956828801451526502576695048414241161648628613037383471001053002938252703395823119922641636979785858 (-1849177231384674929367/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2920806563944260283723189001478710191804096560536108734328895979078588334512512849045295990008039550462998604646704864678593690995142299856852733463724240202711975631445862888157494748685287240042561475686405085480534742830700603353788370435117186 (-1882629718144913037/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2750610027711061992344461625038551196659460771381328766660374014125497004750806220243996610880785561246166638048625373118623380709038814230416123766195016551867934425107958455345740806047288102814787176380219218862951356123027967780108610628722818 (-370990348436406591/100000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3191577465135732448911716026524750729067930225261671085086079662139583463418584806892591311972874248037490047991157465061152369250421222330579257464490445169830381395223779211992616914158604041903885828068811804581389243878477054184457625305743489 (-57436784866028287839/15625000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2212724511226502256261854833420302073885651939705485806218751746597915672603413527872252963427577941358382096155288878665594423626279751097864281561764321745551816030939399442078259821931883478763646947650366063651808625709255137397294505867812994 (-1873293302920381189983/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2197394173012821357432732989887918835279455809174241579574711054722281918379534390276671762541676949910719398825891752456546273925442669579778017754392988740234196857437479877292628958040807331768741571907082122390627653518336003734772652160434432 (-940633222939545402459/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2386765418249569357401561992582967467448496111483428460126708061619666468354652874038162977444073576034352653111639406081527853623932213815376211882162517298732043348161207188108396745991510953709334704113351120277356233605445372383444160579375233 (-1850099832980721111/500000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2310400608083365812658919692524294314232076463436592168590745243602913694561654668809864948339148814600258837016433524139718480870552669712151699580554675225674289500381102645951345790885754241828130796461453580978696556038526882069919207608365185 (-1796701327418448717/500000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 442 35 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2928014374983026913488526101039006207894253557383792719220442335874045425925050249239341713684301476020942879019068488624946945249514290989100389044773614223750191673736201528863458479112355404787396498660023910887095348092691161120781159521865858 (-465538350596047636209/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406689847428366402522243931993052287569563352722906966825780364404092540513357124183161277374712813495061475757968184327104559948236921903812624341791414753163752565818862888183538227590469269847186335940310260265536862529473672182631806101393538 (-940243380424265022267/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3111366955786160289139928685661106630876505985973935778775361501736670979582379636370694153480136026268908156166170983231841668261322888112461313235035207498918973718325986825081545108817221777948613971442987703355495034374967832673652324623564930 (-929534403013016724483/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2455862118730865472749657303997654964990532181046575407741582172570603626427676673068645265420878751478080168093923344925158270532035923339063704693857940388209419695984697632259243310755777612718064693269706358943402339490078042710548104020488322 (-928061910610659279/250000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2244177978104230032382882483312130758525786724930808337943118018569665273693430517241765736992476652124601766029724813320090149187505604857014151974926252547960960054256158448420492972928927093826392741768348882665949192714983418180005435410395266 (-301064319465382047/80000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1359953916596831656444174836116548169915960689572268714821435506767129692673696954002437406531776186072562621550282422977240890104079614505127494157590149587004533404835880222657264319878424833183830172529950474548990890455886918765971442441834626 (-936942393730847245761/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1304110545974168605723864592991412446212801654571422682483141103526007340209141642767571070154815361209541498528428349169751019908893690832379491156079546951238496211993323213206802444895340356615104404359268264684440104835793646486156858796699778 (-231733763799106526523/62500000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 442 35 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1981897256524078538583954670364306228103195863039584940830137288775790992929453911419015725576155363161903418339499779052385802727670199705613252868516708128255450011750222767383008765220253197102372652400510897025741454059274091368578859548532866 (-941018597607634073967/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1103033340931185423636527970039516644610374459116745398872982471536303905029183895418765215531587238442076734248583339137359594692414840136948759184907439722111352244598060321874254319739722877567416329329561729403612158414455938080199961003901190 (-1881630666633445828017/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2350624936304949043279766324416099507645589315277183235339578577676995842523597328158048804286962397942567509355996608708711365884719870148537916582010128546102270755952503350810244349114631711328905510084488003730479423231536637809988953394188418 (-1856724711568991907/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1590736448718077907436291624187773822768157590794733312979113188866317254921049685681977963227309035606663009175774970935054172827531394292361752156094982847609283288638251957432413751989250498712538776180213164732424025892099058124212406140985474 (-469619466508997862267/125000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1723716061473579011923908165392816758907229485235001620827834442704854126299030155461822759455928769898417456802898782153557794213727935124848889980240917234082792266029897404378843759750538351517521618945579791235799067681356799718684609038790786 (-58543628720729830731/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 419987077715753727558146857623107424411648361891837950998906266487453201807154036712131967751400777312391273430227494342648716797079949035098119015614057560456015377865127293228801111430676041629246974931054525997363300738702014237892169192775942 (-2913575706221320137/781250000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 442 35 4 :=
  .split 2 false packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 442 35 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2337327404803766302038648052108166296219430411022836296995043555377019703463223219791298858909602485784370061990292954824900988765385432432056016091264360966362791286364165519421349549416104963476948106037321240021229578134588161850358772977160322 (-940587308300513073/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2494095159048567128863656142605954002301653240583752409999332410285996261123444626112907645365079076716845902703899318227478854550316875633367598120007005732278588051102283785731558029020520461823359169207727576174338571829723305765158089793347714 (-940971165145296849/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1399183981353836333647848206112992372523269538959956232200687597119583124326044178178896850504733524387224677101156374726948041468488453932999496940232410920471855425302445575048241559823934014258068320217364884523888066090091169899800738338046220 (-937073430738159215517/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1177972263932939268930001411542463040526053725893650085435159061080657094165020772695418733544469712350142951558322407996948572538571117587000896250222026046012645931734709479637289620424505704506793915957518524310885006040677127959338607459348610 (-369958438779682138449/100000000000000000000:ℚ) true))))

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 1891989474622313391450325652769393784711098720483587712223141197563126689377292877936442774813705237805511547372437354898891134637377192186829224024428963688972701051021854443085207402302678637638777408763581426026894374913705145926648276809539714 (-2912091843639724611/781250000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 442 35 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1683125773866129495230333353513851244848043390140472192481328936383893710309507254152600190938061464866592626668620428965122420782023769201448942475245677649910741932278559762380875635979961179169224456498850568555883984799394820152326435349160066 (-1881423387315130370409/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1447714389475757715227190250873884187057716915768810116594026100211945526446022508698191105515757896122366176620405799603108946019880876335096316196002842850567208971341711157869402982272970240736927743433882456087877934275531352121312529102102788 (-940773563210973393831/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1563924284542673875265313497033289124224967562396610823078055536165809191323439629861429957096539379897678865376983929259644511700559511504207030417322212574399189136260717603989213568545586566247579910275839707106529858377919224081616256875614338 (-469246572992010571791/125000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1098704366983020551182343041742523924347518927374901160691594407397537790355848431365411366365481555803037030916758190626352011937209967583844334699621948493224899057116104575237856466433091286708178472508615882320282398397546254676889446054752386 (-235158300216453925251/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 781645307757340159576685013543227291722038689238972880896414625067844766208627538082922201881481330946496526133062756369082295839040918495825062315349373287818921815713862093262357332448609906986153149230016484393139720225508337697167697401245962 (-187185456211090476693/50000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 442 35 4 :=
  .split 0 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 442 35 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1308940584741260392106055079870820620042214781528818855968142358029429332631501348760690049669630237868005131026652313656388389407056187036990555804711824008724688451098080351687340367519106230653355455870338526603543205433861604828340237866737924 (-1882811020431251385309/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1300169358740366128303747025664836123855687817324334772644806595463073908543625443375259099110650304221804417558772031045177047798156098836193063070194203446832192976929153414326490204424337933740878943041424214351226744168785306898919020324225290 (-186938397297445758489/50000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 442 35 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2457703975389428841640832673868265542568712205734298278454148718965802290237618598806628228774513641046315801443030823044735639417180994576795058052637681036065429600111080000498055041986770633862102181417375049455257374103826712393234636436385922 (-934729371125918440113/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1423930988527969471876195229416128769444932130746616688558801192875929563634326685378882621386582874865624062205828298744786889213111614736367815118070165691274414071368988006829524519333493235786384599028745322644610072732922514029060652978151696 (-235210216959948058299/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1323045779490625463763254315026868352556116922615351097405562057010713052264980345965191053161146993467552441557006182303421168904902455776556916335242656145154486505443908145856214720093068623273370000457390733910636831589542677843930838811336971 (-941352060667854506703/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 653588200375323588478243158295616396103090689312267735355578390602082065262211848584661581221272455562248925064844310481694664093324854764131613510871389605877492186095884690483713419345195072698340345804575565617029525337461814803324836150694160 (-1880110001162908097121/500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 442 35 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1572127973955763543568147744487986429422310134030146801262451841924041792216353358841131142968255309971632608604920360653574187477556910648560468573191101625355862194570897407148326728341924358953994197582912784114672361853782570401072758948221058 (-1850335438939185543/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1017767252435715158392976545811984223203313278733981540874100697517287569846720655760280094272093783991376271828239110300143143957006890500843005295886047625958200098118207162136987973575276346907362462681477906338412604732081377231925850179235970 (-938790045308802698847/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1297163516812362918399883588599457114755670447457809557964570024094093609314591384032343993058457280497810113868098085457984660912305650521206139804562784532780765855309228563244368889282361334556098905040015076402664761437591869173395323543728259 (-936498056108775753/250000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree37 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 442 35 4 :=
  .split 2 false packedTree28 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 442 35 4 :=
  .split 0 false packedTree27 packedTree48

private theorem packedTree49OK : packedTree49.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 442 35 4 :=
  .split 1 false packedTree22 packedTree49

private theorem packedTree50OK : packedTree50.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2614015439490341112316002375888558742970476199936028199893302009166109037462570288966279255279832883461342323398079032242980613974819993895193698422297277568210682875029222033125336912301901660253177241682659175202911758269198894042113075149688962 (-939728414725662527679/250000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2281124456293425116991061380246253351509805603807828767974825775696087123200513530003085305587861536621795138537415848203074907291577523063023333198709920052344590833313866343179459756597326078033509648743397220688503739068879387024999521046552706 (-186248451800428666119/50000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 442 35 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2303446389968499722613084623291088929432154108023081913669848905666198359118050969055636792091659605379518808020610433901854471304762645136133826498836947182996424102763772025897348033744734322155352095618915034234309710173104967489110064776028290 (-14569612824673257/3906250000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2329620117808887170242227101207322589897662218055201887755213909821862250944188514139774958300619384576969308079098640383807838417976984143732482668884320572077551611657862580991005238567224449784657081846620522815375186329831013309295187275911298 (-185962507473378898161/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029021338727015332224092575788550902185698479677024699873919855928063627640730688410535973375980864085807084056101006477829596935310309861574791623145214772304839683494698992090226202877254198830185138106937156798384695566407922282781378486198556 (-935648481626229979239/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2429605170944724480081203702396557555358641704270634931216964843288758564759819668624773984226314013869834314942421771046299331674506254564758379038354668152848588593080439342788544942211606844796300879137378379857164756463522518035990838552310048 (-2345869052714916993/625000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 442 35 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2406595285718081396791802593267400182884923624154258469162196069630749622396251845867314648457044697298478384100934204601845021850919347754896313684075891455000942659514589215436194817134807799495656634962897666817066128184483614321928787564855576 (-939606407992171797/250000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 442 35 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 1935331776811483709372344305883198528252933940521499608765601837128054555948815612314209997723546980995064078141555879743695805410509765704112469635425404148029812153523079238701745108866439165790001837613422867262476756278968384192729498908803201 (-1866960444127191483/500000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 2372213857237172389536972029462446747918656407333252256070835613960097868766744205070389167064002358716873176807683064224692979224942625928360359884738722060464724493983323389100893907572963637967955280701638431209272772109630134162394942109360258 (-187249941822352043553/50000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 442 35 4 :=
  .split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1740151154234745416369709731938494238470642402796156661764683113154088779072046398759371419042917576871929333209894688058833242081278035549960910064507924325019263999506021448543800871945592151303575870610457753578142789511936100277296460078154011 (-931038767798632514301/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2135609835952844964940162296136698155848448108448821382720476873474710019103867382268929428275391781123810193532705098911706566585325830735392679363097885504132745906481271086729845088908814426264669167574650633200555600105466043205740107320963356 (-469325648493197675817/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1314701540835817328189718048552749987678592097177212646745331457025349467779223376291065571650954742307798426800413316933917465330876874860798849964809627768747296184016466223288535005388253245509227760646686252159063838713410569091554121500577922 (-932496569474467219407/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858747521248416926776994148667577501480449989567190647436654820318802704120466915507870688541104837462274180066343902992591715936463945753504898254125849377452515492568520511378689138561387270570767616125407273503992336878831108554904236650823968 (-940139542380064393947/250000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 442 35 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1963642551183746216572088643378280384337752432484191657643115935124014095773625985563356928774523293031166800352365611190181286639806823318864470766264332044746573142782750495688371391929617208900521374364488323013303718150024464476278589282906242 (-75232611048283282827/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1447920420702961325731162444516099794084153093144065845011050167690933114684126264082982100963635529259619235337087648778977402943676163030460449435935715684605377923089055454242931176517508442434734975526866109468337909538736502367976545159094402 (-14886518681208216951/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 513461856635138302185004325189057319446275808554963433903024032771671494587737485277221901158195697430336116662559431551071449652134803742277634239150983881245589196533175381280558899013682626160352577538961278309259666142489817413454753880244508 (-730115390206766547/195312500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2105863224488345969403781174191314536257417315813657055832045368417437537980831517923461837516573949647900426432012456556732495011981247333384591952575983285436483921842989111375537147441379096257775992777758274180381128334548099975423064534843680 (-235325507020741699989/62500000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 442 35 4 :=
  .split 1 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 442 35 4 :=
  .split 0 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 442 35 4 :=
  .leaf (decodeClippedLeaf 16 1834484153496118505023033292821176012049000400353164713089973261595589670325584203083066099353233456436268213338150019558104096480220869190586211463269853723414299940254368097591307331591052610513958916351157238659441739437490185294455534650294552 (-467565688464250842159/125000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 442 35 4 :=
  .split 1 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 442 35 4 :=
  .split 2 true packedTree58 packedTree65

private theorem packedTree66OK : packedTree66.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 442 35 4 :=
  .split 2 false packedTree51 packedTree66

private theorem packedTree67OK : packedTree67.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 442 35 4 :=
  .split 0 true packedTree50 packedTree67

private theorem packedTree68OK : packedTree68.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree67OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Collision211S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision211S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision211S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_211 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 211).1 (representativePattern 211).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 211 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,false],![true,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision211S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,true]]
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
      (representativePattern 211).1 (representativePattern 211).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_211

#print axioms solution
