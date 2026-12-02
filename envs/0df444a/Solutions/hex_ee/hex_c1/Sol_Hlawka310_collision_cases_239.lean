-- Prove2me | solution 1 for Hlawka310.collision_cases_239
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:24:48.70565+00:00
-- url     : https://prove2.me/submissions/cf4f6356-100c-403e-918b-6a17a6637e70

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

private def supportWords : Array ℕ := #[16918697601996413661641814926078969723567095425589446885182685769439785028011360608118037602167130794840753518543725319405177783858970377149542549795920392218299186048941924401450952444285042164483712127253142479191852725246084169643807747668200456887903103747971941551236544028975366471985156903294378986781935791581445011790681832578753717293093388097191329750962585437170739214989741066504520792589930855706640,
  104248567204584176166365255795620016818238403924714921922817022309679713227948027565337470411665315410292970929898699634757501069522732827935716900485913367758651882237488618808028722717200463659209196922269259950726371725330674663230112892891953254511173996664656145487336204471023726404729497771685773011562709923082283159849052892860105106402975347174688703674408887190606960371625622993039030223212260876177069,
  534631002864426604332055968425968778912726074312975563350085091328515416072374986510309801451548606941058695212609715641334568016730663320648710198554837739137457834550053197411006644747858196219353737776932324454864613377355639163383317237159635532638160061373492799227167498640240510717504624929694886938046256931338442519464933879989892078299866478345529372869224660995226628145595930996974347510437495224563847,
  420781477102232712715548983977514772681602123146860691415028748615815067308643033515952214528676396622084487935088662500857386173063604274539865805591898583451183251560670734989189384426942731609516790114426237676874846555777647339440011351737036305213228317214324743448069318760680896401692153010625675343654434174440442900272016766500329809284995817848306202884800276995255365047666837628644179988188511971594932,
  318020695497027086723862845094943505770162170606272624470589061485588222819913395098488626298768247509475578226268403555213447836812875999987711276289098321419584188157107398282779198321237069912217963396642548389377887277910937353802421558737125094780756732346904201932472374623288492783046562988134533160322348716984080887450846081195300769233689335869214481313760670781437843944484711837326191917399482429989336,
  281577014168647341051395060911162827683234218613420107906800048002108035321803082311463803476051313687924366768027179288121356767766237051959008346687969359550293167906549105662411844593940370596341724848312237880367670110291340694587848004328851589793027739412347620980981975560483879611159112498415156499619473938812326766055288982426585305185577336593044534583301145707376773479896943692573933898082256991065176,
  383848006218023731681148097323040270126807762429904666868582533160160944146639273906093354638451230557421963342811935685812122122251324756583258946218725504283662962402650057985464252156523360279156384889615274815757016726138153739532573182927361734672237697126943775167774671042522659268867284573666300264147770265493644538033751944209780322328856345747516982656759105644279640341444225497761531696683964775034983,
  349039060070340605886010397776456282294447766915689033508876277668686306415399703657966184489407230532413418895636582703248790616360537449662690639640439149140715557557757398746675643982408909661937695326383823937062069371471847421132699279738627936319634309099442534083195755789151638483179779115441244871425485158875164361460981256671896092289144680173103346810221511262311718550853124547848485227449132720843750,
  614945726484885023355125852669991004436496130097205967213968818105634333764663734395460381204059740707929112293416898848167471349042306422130382685452696024256381175281318274986087414160002759311674424695741477758008612271402453205729976615700296459001390279994197389730539800785704034020505469507005746964434730870101836478692381514456430149799197263545190506785177752118816329019791884569323539198069969711447305,
  570495527027250450656374495328852028024080442413360443465452205601282051159037910852684123192262163497447901038708426250197151001112096420883686326857714120913748390153699327916552233667867125591460324262001645434225016338173713883528117864547607459503807788399722353201777845329899632718476764564315032978963348409184107203695596445736384117151963347748117539811631417073013309646093698820545594124480716343417103,
  322002202793255853076837367551390212811176099036605524997594388713151784671760526670475677139903272343188330046161522221216746200867606133426381379937369125955092090950009108501114397417205279032413914754946694357625902349321995946545878662121245212305189604821365279268348939126339150652556244991730480997571867047167907783272244325934543482334574539786970732642051088187253011766827299804642765669665073063373188,
  311039347115700291490744678423196835148588838789667579181324197934406890363791882025093161420308678494694629330780566307942977477665424699269237061830227795754748424293031191422775354648226233157969209260185546482739633336102588759686365027043341020097816215914353783546592759203466797626958378219591209508601034874599807165866878032190235727028131714892752576682297282757019417673072257661758581018391489104092666,
  83842760548857684232902253036767723240506519092108460858769930967339187502794897225854274830417186955358320937071341159615404150866563504086241337072541108690403174486866647140919075004103672017603087599027216481992637130097327264798004546321780223916213954611133318819633427231089507114102768549106895729433098703255952254822162748562077546668140711753748202107667884544806683549261476570413464229658791488693491,
  437500843412216996448421481607323847248784078983103274545980502484409324156193860386378292287218890976292297636616711238496883137300292697702377003305221506942203735029804763664641743245728049573993272157955172224549250270342098579130477531804701158930497675202971492132155929563155651892769956310194397079389426873383504238779998201649621116542619749832132121520895722784598761558517057113350210101603668426510786,
  661293854348293857447192509286759876957849952706976986188323485045433470116048382267591797720363269467536543727320586296450618182775763054201175596949390531693769173504237887371050603685567506157617109855291758918268047485066300179674949618856809877691513515211873849472203699689477103567678553520863164517435778453905089184596924122956749159692477596097441119711976141691404163870099838821524307028587946436199811,
  120471758369926752394014474944448594564722599642854240926866621999363797717646737289003810353557277034937865629446007057252385002510956273125905272761230505772474586133218622605076870922658856168311484521522924857808895132325240055713957895182307293534322611259254069878059458679954708778219109082437236290114631117754645413386054748620840028340261047741755991867172405100976798079442199901610281369456328217489911,
  374119684015979773653439412259245100664535271483683278237512487882026432906019962280420320716858270344186332844121024338425967759286725660857052424691577888299258453874016878699365063091208944879818102311115450170760311742262066678575664493979890381892922449230537205891609657448548658823398995467045313465664455460552830712399117336763015816176662275645120762984958396735744000205986448635017068969145927430393290,
  349729766410308703455066593968578902826812426010578578400762613346814718136907260794225195962513699053910513546985541648945043343998161933601321751503972673071559022727364997078259600313125752155348218441070163129635702484457426212171404310218092539506819792649039767665380409082318889190217093675443281892694371552299564210773508990435932101196193737996481621821556634660313879928432830737634916496018906242894522,
  123759824284710632767202910010472429747265653154903494494760889622005815309683170951553876256504573611680032928426831232047984752905566625836435586794755890758493724928399418863272223798273916735181368237977524050366772821513622483644605460260432106073676843633970056136330466931561069558762577187545628202540953976559579069577775710033088386878512137170651812031462950004128464965543047011094288274777366225398584,
  598002713776653201573854208555864475939859439636699811107150881671520193860923482074179910313101243455552679090530041168268455456621421141902808922285441527868009344716518244039096604709287950100748456387377052641812069194861271078381519651183739418154745064074648185647883131187817366489593150087340064632146428078906627464940971860230766813998095388797225783139161173776622241131038282101966192869638293904707047,
  794011620514021314609367326167085451578572852502579005047028986647539102331032229742423231105702822099558107095383293205582771852981802016551322431427766813378833673949299886782060345414771393202103521195952291046739581375608901281552261869944013675173073772435204842747731180138592018841819255689141319947923912492123228833713355179607356122886028773573644888579010481475476607833981410140331859344176377631910821,
  623764447956931871122516959825410887368178211257843971365841019949760614008032249095676682827156256582480305782527316378518072925663851427500614457775100866339557224543943769671556952835116095806535502924517099556363921661292002448261996280401352864552881486]

private def model : ClippedChartReplay 64 346 36 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 346 36 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 755940997714255230932960484332356112854161784938513485860774518350039621378622255092239327519709511136636467540912689746947077318031739766135224864933722447253864283585405682751878062532332114799506695678990161163264165337373613375999836210233600 (-1874974606396243330527/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 686906288929640100888121015484354622364499006373066340897967031688711910589560998402840491511385878988522695820135236952773376991267280963085683814101861219174161579296880282436819269458191844078385992001599463149595674807110736200554576052478082 (-1882991811103365767727/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 571112441497631015693278280968405830187658652486585530820051516424140154086650444965171307749625571973270500266247319078475750414041284631033710742028597023495431939464168649589812815108864693999038478570619682911257885977815282243470201018605698 (-74776188309499436073/20000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 600613013648328987385699278072519411724179522185570733386240825929952158737181284975569000548094380357137042492854785456703547365896928704079751162959008924369525444588709036488631948570635443070345104203160062272464757289330361039259792404545792 (-1867671279034824031173/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 776095097384565489486380717865693009865722056973180079339580590214256143739228802814697226460641041785712749568784699593285338404008020214001582711384244603804553718453919275086894434893716731833532641005746359373519805585272013393603812618494208 (-470249027949926723319/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 603466897778670175826826375085413720416327320063232628028732051530175524988840452523870231460124759186633308465573652349556477779791629815472599117525053632078417266217727340714229953339723085619050176300805364476645680879720298287456359695679744 (-29097681579844197399/7812500000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 734603065012793911272860565176183865598856670437498981212913484011472819705686939675090677545916600943744638568522936097918204748498327878127100374018944593124766112947363714074722033306150271035445561968869024225668501910688083723733148839162112 (-186461418074064731733/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 520485125165088725716182556402376511218473829702303681893270315505789751517777401046982626467603302458600931031449406845496691064259232696589505992184239246397477310763700742224680057131634885104977624772381566942621865968820464841032619651805440 (-1880520783230650775217/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 385371565462546116226935285538351037749576356901338997451028818504624187879804559557944213831726869102367541329778066362275456717995280426972399555978773837610917052444912703839946239126263175281036739432721869788127130904686749637985718753538304 (-1175407013363812029/312500000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2676942872180792023019024800747700000256805301621859140720393024099718783328879430014518188563302289840768049786083862795990729896523814093858997791341082148590108416843546040412736542874413816071068509195473082850781090060598897036625540371239042 (-1867390438535172003801/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1698616040238473948053543323011261636686105982570918714102813432261367547878521541048254602793930734573062523077451573520096708306299783428475862406834384527050089224907635009147455445554566649232770849422354358712775007634010199094066665710788738 (-924488984570483581629/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1778188790473245693687970305386163735285528020271704535009767630193625665860592107823619573076556150661671819026889067963832550481934885474566542230005782779239747822130865308700089943540502710991694730923183862347138379365241814423919698223464717 (-7353941012612130003/1953125000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1700093604514779082687600190280125439073971504028438733744846966854706641627827698267734037585301040821807953674537010080347657806651680478454341718769716551528211909361256937415417516214790965856106924633888423548367172581024028328307478397677696 (-935991455057856467763/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 666055954783583230813302164189334803008027588830496388547711509956104550810771811133291656711717677221026984606219959811358241227998161048105811984230516724329283432599859247132759890889872007617667177528296442674032459028125138281861034116317314 (-373979389933442141013/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 849173149467849307231078025116756029095675085111837688222043279440220042528603823123261266076056843638068931001535396532209136191308094599898867542529497039107457204553081825870875753183220761976737153327580031972275990419190506790449958346137730 (-187309991106993793503/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1896678052505089000907860908049868190890874425607771178765565397168698703287896365565379204685762421069766837408697631534763771430102144926760389506048833581204339160340994858739141108096157653387612108012583964330865666078152795164661340992303234 (-185909990994220217643/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1135287672808006495878595323267509011210673456443605068967016980049409699987249043893474351339997637859026752268315321577355173944816510446782609623846505361011571030955429880999624866105573172309033397527112933467150282159877252225402242693894400 (-1881006661256866449717/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1190809441968939243199380313724672732527538014884493063955106786697986302186688504222752436379888231746235669441335641567193371885746823044016597573359767456591595100703958719432636621537617734778070603002593401330247435024367354187753342912786562 (-117536367919260721551/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1498277942920285544882097486722111243855336233915458810743788790005450244863026204329161067224979349510828361458025779773701105398534823027525369751866738547524386199552836535803342976172653001760416454014401513632623221526353220500576812696064256 (-469901232210679104111/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563099586601370194091618991631299473719344235614599015683354017234912985277818325067385490857449018733851890260245601762125264685887157213927365644018912496822318113508042578939756495039418931780906815482255734343509602441534004201025198388015234 (-188069362963016130579/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1317978322944018876977397006089158810233361793620322751223171927269068194192111888122641488557099720460779315811169509455424820651130381808860252892059601006691650524349874391144838377351410061866360430097772601943210792956268430643523269295522048 (-1878527552575082390469/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2262070917614647049344832584620409510016023460727738879539047719448969293698725896779029979511324446221396356921672111513546975381614041294452607237496708887667174448917306668430412893010016928446741236572783476085330037683332321258701681551245442 (-373690719227322486759/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2273803393197024346815619888931614015186410453091625802774989996433799104301858520979234073283032171660710000529214292975686829131098144405736128720572197907495339686312871919148843072098033953929366932008323996812182339795301822715875412223942786 (-7518606177193073409/2000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 601906894964553220951197759378884103705393515533914913522998188676146155369347801338793946106964425588309923093711269341964167410593145838244078008146662885553409966506439965334491369482763954208866450250204956536450886683536734966050027543240834 (-188260943368190610561/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2102839279943035098197901618491235380434967210208362498299730524556787221193648229255488458068102282309815680891286676900956117064429668720696437365321292508201898833460359299663120978753663852729634979189915680333603946358981941225563278476935430 (-936382134328828184343/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1422483274035024745675810805457910986472329962528666190639260642214725144918952819997825935568850543573093779555592942950728405399027457965095380791278750177461422829423438800533651609449794660984671803834676713948126326627578375318206308246216986 (-233837202461258540511/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 442596595560178288143643514489125904677252494108750731163902081236177026653723719056180108856010824531164878713474276408801053606953717811609286734989697269040774470837301419176089200943653807181441171926684504224345087874192913265068288423477530 (-469451417455290839841/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1055458021689048894490010108303769228936429990060191742234724710219085941484194139122406182348156799637723695667385787112030690748138205925500562394774348415097217953402188781321255753998872708147355243705347636109239705416838825587481432106258562 (-235237222694378684199/62500000000000000000:ℚ) true)))))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2528180433919703461453533036884740529349232426159240571333305546250454607490432851377146832305154568177106958064763033369319864603177711388983511426302096301254584821272105139890838534157985419277043147542992843643311690491952469520198469181251714 (-914402836665871574529/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665717515654802186073249724772914769157961273781895631257673593510985128228968193739556878292099554648130299526499208913289753732185803136700436719872072561808247657717428700506614250942448665599508747102733223990113524013903906089375286913585421 (-941271392827643290293/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2077445006524147884634087574988081474840330850254715353653304095734874286836993560673185954888571317381830131225731086355246469426964216505905588538746626744860838749671725472976607283775354681381382079759403516266810462407939546854893411393687682 (-932696906684961314331/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1013787672025060755036380060249771446625858172795687008878231937935649047254313214987396204096713308518797825603822496974270867575462852041082658472022382321509742775443840971268896285142756320245241016774779939791312524832711506142284309535228034 (-1878869987698178219409/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103118138390372521731760869605354501606523220989675958290825179577212258781516879443819116737561592204310382376638636619945657698451170218862161485912062414492441272576567018575174663828155607400441075163244906481011868104499831276817026883580034 (-234365086337857236687/62500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1896180347740309797804193774540791846181023056367612203127340487945820125163432420978480099880673148777839836235846796160265079783545439461788922161042210665967037218313276038328584191905569893028402281041548627002096770371255421869738967146492160 (-1868185771600082465739/500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 705005051291809655699920126999359793438767119940203062199704043167084766417046793946894364766673532886773904247148744585442733571678402435285084344032405049678468059711476076286661892359830096030858619855921350145287930360050109710980597836833024 (-941386408210278225417/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2164048344476586884271545611064189256617042491528883775927554705739801471975018366232771852000670575274557911360532447063513862049571800493811898177694516809155560242093653113064216654503668991064823706213919713791656383758024065634512639970316418 (-940167152349047030163/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1077564547241624605551445559599442547021674817049318048400419087589088290167706616215317490477983570574256085657236952087445024795851624003934666156675231283827749610376728274401650407991358547464876363640134405908701328294946106369682855929106688 (-1881515287838705831463/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2825137851994869850026924782769814008269621486181730574257618309330946195556566196662697668218255484513015867240189526107240057293387541387389600911580653328588246730897585209988513109802792766742211269152739184779936407668625755877041177052590212 (-462784971145537617591/125000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 2747843270566181558395007397797377029148636145888922795514213326375245534034408424941374323792729059634308788051694437274380901038504644760749935797175043296623108572496148452131546449565063200810029312622674675499860112592732444979091905048404098 (-46272319866244919403/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3034661113147418680754419463211676889001527928270028078293064214231595353367963951976439176144954621576686607820779885853416421871033450182761683193179461783555042777171507068631889856422336758354508656055397097260832498144880719784387735214522637 (-90874486537339990419/25000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 731167552904772217736971155853905402226482618118164395838865302315811446960836317224669216919710527159135415565817980237806274740891501377838110978115165074310580196757620370713145345676911467514047205774139100263954960957049337048569761772806274 (-1880664944789813211771/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 934261337422005509813648789625960935129558958501036223935935423804486500255622540383245925089431076468797825839994921594490839445157301650603227555487866126303363534475393820687511819747724925799053169790568516358875181328781433351661282921525378 (-468282364942814997657/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1267228820456380347606327991233908960533254290338408880067198438372835896611198837543994569549663836631875769360055289017472836659751040740571239665666355142904388765673128342369793641595758403679928181454651197731148823326292650902501088616251522 (-188223888623923429677/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1756283920263402104525460508242210824007902320082405786949610392661945659601406447763918475865614651954671684212651301525004676318671467616604890941981292398227908826916907033474999765443086061198714039844934871667438615510824323408344027203174656 (-235300303846384657359/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1021019289959107322728620220085156480530464988641134264756213454243991749412066002615630995359299514074288713434109749482439582180272959078657497176485174354379802317404323846879280380377620338673305794926561768580094060685732474266585730578985090 (-470523778115933547861/125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2270100535385335019675562353213657840049301159894680087535843525740185026551917536731840603081943156329859354724289639730273566382765475226623143816507177818110209253974107340103084780877274295600103913329956752751162965612873911633433153159201030 (-939731791682367568743/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 856503407131026444284349390284737000749900824104149592745413096734351243086802574962359927492559994838507037382298888604443332707752546318176671519009540518933221244283720160629969712515834898246717389402316710693167671128679203402481763342012546 (-466097608874008096359/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 536811237565367924901917067355874178461389301711695018223740168986046172295610883296558878642935474120953809279047159217626617366695440498365850577148137447932634451043847641868459322071426199879712018287353978611408000613277446515859326863180038 (-470244641353130848593/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1772293406165844365293546151588673788568096386255068882125982372454036518785946390889825886919063121427891743972221639907503451984747325617796554266099739855324680134931450074883918157243981496884752076130694157348009088256004142004640073581625472 (-1856569246575978375549/500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1102157955661419026174811078411296719372155398087006070249554887895899477414047894006892403883606588215611164913270330453138231636379583626534995542918591160641039142134124882731256455830534362018306128933327055352156066797834919758342897155412256 (-941180418212342865021/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 562313371327093278307213198809091819253227691037950397305713599995046460557787858550112124812229066305476521157934669400906783057020657953250841309720478526089439171070681201951325942121453986125538484327033385707704373834444602888538860541538593 (-468407217066354585561/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 453120493526596057028311735750059145737851650612861209389082448645768106727315710473031929092009771289488887984995660594531466023907045581263302053952446342070558420124066746471120569339503708270558318291916212245742306620971484608269642127487232 (-469851408173874268641/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1050053361568817249785098378031975794878839854345106266151964610287358998240028786422736139226945719495513532399461087734228654967690609739370134544333852782583265996404228925145444467763725267375594444397485214101723375885917224632649339672461602 (-940514644117437581181/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 522853286119084982201421494547559441878760865780655226716557971616246494046096927728291789051851369363170799934364050793453796180969658358025598449547547070297851592428721496250886159451308534566672733186558344657653347699958772222872039062339849 (-187887521677574307243/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1119837206146807856174468835343138731177269745822674102779981264207891669850786277612300673704562064574497184960472091500628269619061463225596055409565590379302591700789948393390049002274923617280735465380908816338829343270423897782846634664751393 (-469330315429729835817/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2731945317623901478564638859314299930182825259962322786831809812146589349601430963140487028663342384980553884661470635489524342625292689847529779551010602877640430110879906074160635697328482705849864314517404128179441913717180081798391854907949313 (-117360972498719113941/31250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2053465993121707883180925430960556353490812616573329553465293401547940482886258014227407739050833112140969014811801595543785248042590692415476187852146688130126834369116160102355343854129389664991686529130249979647528347777338203277889219445809443 (-939788135152845913413/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2300933642498421957521678676580895938095459762390125297592408068366154435508481484900145249821244404664943817602313836808182429486481023600486822012741992802577828667841494524139959670522843329047928150277457661395350696201098086279008387422126346 (-940016360344516914921/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1593380290393783662249846383373866177676622122235628512667623908832255013739286980783902111419727584927604173226274452338500101942187219568760668705984322380484499380172735734158373077286834226083171878896397086564176538024805618690834384703103232 (-941269470460814710089/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 349613192001247257290500138569981442963140348924375854943835294686414321510506407781297817628010526357402068741056913446583117653479685593541825239699929719666940866135696643054329259161370686039395566007064055552225351550877647919198718962356480 (-1882771590704329029921/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 944711079774788932594500705876484111127670850588516243670333778907424318057826744784498844541885898452985007748239012306802641580903578938562882838645039607967451880487539248392896252007141147878168273078611550534531064409302484404042776445235456 (-1881739793165194084107/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1060852210942866284927705153633612146698601805544199772411517788380882350835535392844729238457543283286998869748110727352242303693046719267414510182612530709011074115786807727632820779077366088164505781560413109009602154694661312960993113150787846 (-375680326128939897327/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1106987369302157784333737504952862376772124671663427087604028085259544303791214364428084411337528805288467810569331645531301601262657316090148612285909240803861179102771800828432521015514398382069327271921062821383080627186261903983233403281350918 (-937978469221153615017/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 418083229360509421620431734153543160782220677620620598810963093567876626354494087624475425309995521538373230954629542686686335425331692435254989849651151840721374164571027380584283902935535998952141493145783646423317117517602905766952717980393734 (-235331094422341455357/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1839248345620685539212625051595332023531699131313791027159756051354945886489350076395386239429430853997062784574707336797516076383337980052195768090013132033842189021027880336962754289005230619013108483589428830206447349010471146351223865431076992 (-930257848144359450099/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1400887346478260717831965760201541900725529264895918080957193904812898707675097101808154966057940285394143218137167818073676664362485025564129191515851885329343479066983015982108863118654785867998805131792372793265018624691134965079651886172979331 (-457960291401109845483/125000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2631652624181553617162734393230114296171981022064478738954592377309014282474621626621405178336116037109208474143009235526606095880408842558256908617425920862720385443801939270655946875081582239249839872021630556836538639276952064591588227106369666 (-940853361236269990131/250000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2726279198406493508407705395270416573808826947537042335756570797243441182268540636266004642866221767544476746050481658793590411393402114124681135989585467630603552853172043910061519156461106734814107550121446384237321435888061096073723383516704898 (-57845324002407514791/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759739972050899793055388109435985328412618254435636364104403059274707943561961494167056335122298880713969189624061307673798983610219109774527490034459526455740866049110361252717394435465412642026855186018570602462193312544149738819040158913892482 (-58808306218887465759/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2024921655915774847831438470886089212420705041387351554304613270618188021278116859558677106047524864193157623256944311145850459737899132729496245576442364029974222632925955123087028884985124849584654118117213019726416203604422044619648004311842946 (-93323172733235997/25000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2757118504689248708350341133684302982903037205373099831132961621069607131425419909451530307850975857573888661463019043934141093730639805510900622218366996352315544645483244911326251686855278715541191606967367738347594555539351911813214538736267392 (-92688035720621948877/25000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3023150010434826394570414789080223940063962325139974247267383870455786979966581237720097396277351997817387690814143021029058556961650185033757262046679092136662710737760127542495041132509036005640361250259660259550099166419417808296469033506050176 (-37183496494479127983/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 965438628686327188096714312312435393478967469003463250573455209214640470439231979248398377088089340556526013396159446284756181701750911676273113537166036150551606581211241583656203105416891577317051684504264976941190670480841953207421587932537096 (-939571089967870838031/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1619233120039588291950726695737332203438318145928204427270428787216675967581847412653194141453755461114827812558259654580063650796878887308766236367794550296251389668739794896513282978361701481089174574327790956055786688112634321732202465877049608 (-929299485542811219771/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1341991457826565030055625984442101397447248350200364427805738491510105652497589966292968223627554827706369776479473778166969882300951184064977115436755007705007653338078856041601177999922657908271060921879339355280845849183847816043468476338409736 (-928950161057022159639/250000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤346) (j : Fin n) :
    Fin 346 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough346 : ∀ j : Fin 26,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h346 : j.val<346
  · let offset : Fin 26 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough346 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 755940997714255230932960484332356112854161784938513485860774518350039621378622255092239327519709511136636467540912689746947077318031739766135224864933722447253864283585405682751878062532332114799506695678990161163264165337373613375999836210233600 (-1874974606396243330527/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 686906288929640100888121015484354622364499006373066340897967031688711910589560998402840491511385878988522695820135236952773376991267280963085683814101861219174161579296880282436819269458191844078385992001599463149595674807110736200554576052478082 (-1882991811103365767727/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 571112441497631015693278280968405830187658652486585530820051516424140154086650444965171307749625571973270500266247319078475750414041284631033710742028597023495431939464168649589812815108864693999038478570619682911257885977815282243470201018605698 (-74776188309499436073/20000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 346 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 600613013648328987385699278072519411724179522185570733386240825929952158737181284975569000548094380357137042492854785456703547365896928704079751162959008924369525444588709036488631948570635443070345104203160062272464757289330361039259792404545792 (-1867671279034824031173/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 776095097384565489486380717865693009865722056973180079339580590214256143739228802814697226460641041785712749568784699593285338404008020214001582711384244603804553718453919275086894434893716731833532641005746359373519805585272013393603812618494208 (-470249027949926723319/125000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 346 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 603466897778670175826826375085413720416327320063232628028732051530175524988840452523870231460124759186633308465573652349556477779791629815472599117525053632078417266217727340714229953339723085619050176300805364476645680879720298287456359695679744 (-29097681579844197399/7812500000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 734603065012793911272860565176183865598856670437498981212913484011472819705686939675090677545916600943744638568522936097918204748498327878127100374018944593124766112947363714074722033306150271035445561968869024225668501910688083723733148839162112 (-186461418074064731733/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 520485125165088725716182556402376511218473829702303681893270315505789751517777401046982626467603302458600931031449406845496691064259232696589505992184239246397477310763700742224680057131634885104977624772381566942621865968820464841032619651805440 (-1880520783230650775217/500000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 385371565462546116226935285538351037749576356901338997451028818504624187879804559557944213831726869102367541329778066362275456717995280426972399555978773837610917052444912703839946239126263175281036739432721869788127130904686749637985718753538304 (-1175407013363812029/312500000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 346 36 4 :=
  .split 2 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 346 36 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2676942872180792023019024800747700000256805301621859140720393024099718783328879430014518188563302289840768049786083862795990729896523814093858997791341082148590108416843546040412736542874413816071068509195473082850781090060598897036625540371239042 (-1867390438535172003801/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1698616040238473948053543323011261636686105982570918714102813432261367547878521541048254602793930734573062523077451573520096708306299783428475862406834384527050089224907635009147455445554566649232770849422354358712775007634010199094066665710788738 (-924488984570483581629/250000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 1778188790473245693687970305386163735285528020271704535009767630193625665860592107823619573076556150661671819026889067963832550481934885474566542230005782779239747822130865308700089943540502710991694730923183862347138379365241814423919698223464717 (-7353941012612130003/1953125000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 346 36 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 346 36 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1700093604514779082687600190280125439073971504028438733744846966854706641627827698267734037585301040821807953674537010080347657806651680478454341718769716551528211909361256937415417516214790965856106924633888423548367172581024028328307478397677696 (-935991455057856467763/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 666055954783583230813302164189334803008027588830496388547711509956104550810771811133291656711717677221026984606219959811358241227998161048105811984230516724329283432599859247132759890889872007617667177528296442674032459028125138281861034116317314 (-373979389933442141013/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 849173149467849307231078025116756029095675085111837688222043279440220042528603823123261266076056843638068931001535396532209136191308094599898867542529497039107457204553081825870875753183220761976737153327580031972275990419190506790449958346137730 (-187309991106993793503/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1896678052505089000907860908049868190890874425607771178765565397168698703287896365565379204685762421069766837408697631534763771430102144926760389506048833581204339160340994858739141108096157653387612108012583964330865666078152795164661340992303234 (-185909990994220217643/50000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 346 36 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1135287672808006495878595323267509011210673456443605068967016980049409699987249043893474351339997637859026752268315321577355173944816510446782609623846505361011571030955429880999624866105573172309033397527112933467150282159877252225402242693894400 (-1881006661256866449717/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1190809441968939243199380313724672732527538014884493063955106786697986302186688504222752436379888231746235669441335641567193371885746823044016597573359767456591595100703958719432636621537617734778070603002593401330247435024367354187753342912786562 (-117536367919260721551/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1498277942920285544882097486722111243855336233915458810743788790005450244863026204329161067224979349510828361458025779773701105398534823027525369751866738547524386199552836535803342976172653001760416454014401513632623221526353220500576812696064256 (-469901232210679104111/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563099586601370194091618991631299473719344235614599015683354017234912985277818325067385490857449018733851890260245601762125264685887157213927365644018912496822318113508042578939756495039418931780906815482255734343509602441534004201025198388015234 (-188069362963016130579/50000000000000000000:ℚ) true)))

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 1317978322944018876977397006089158810233361793620322751223171927269068194192111888122641488557099720460779315811169509455424820651130381808860252892059601006691650524349874391144838377351410061866360430097772601943210792956268430643523269295522048 (-1878527552575082390469/500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2262070917614647049344832584620409510016023460727738879539047719448969293698725896779029979511324446221396356921672111513546975381614041294452607237496708887667174448917306668430412893010016928446741236572783476085330037683332321258701681551245442 (-373690719227322486759/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2273803393197024346815619888931614015186410453091625802774989996433799104301858520979234073283032171660710000529214292975686829131098144405736128720572197907495339686312871919148843072098033953929366932008323996812182339795301822715875412223942786 (-7518606177193073409/2000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 601906894964553220951197759378884103705393515533914913522998188676146155369347801338793946106964425588309923093711269341964167410593145838244078008146662885553409966506439965334491369482763954208866450250204956536450886683536734966050027543240834 (-188260943368190610561/50000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 346 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2102839279943035098197901618491235380434967210208362498299730524556787221193648229255488458068102282309815680891286676900956117064429668720696437365321292508201898833460359299663120978753663852729634979189915680333603946358981941225563278476935430 (-936382134328828184343/250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1422483274035024745675810805457910986472329962528666190639260642214725144918952819997825935568850543573093779555592942950728405399027457965095380791278750177461422829423438800533651609449794660984671803834676713948126326627578375318206308246216986 (-233837202461258540511/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 442596595560178288143643514489125904677252494108750731163902081236177026653723719056180108856010824531164878713474276408801053606953717811609286734989697269040774470837301419176089200943653807181441171926684504224345087874192913265068288423477530 (-469451417455290839841/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1055458021689048894490010108303769228936429990060191742234724710219085941484194139122406182348156799637723695667385787112030690748138205925500562394774348415097217953402188781321255753998872708147355243705347636109239705416838825587481432106258562 (-235237222694378684199/62500000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree11 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2528180433919703461453533036884740529349232426159240571333305546250454607490432851377146832305154568177106958064763033369319864603177711388983511426302096301254584821272105139890838534157985419277043147542992843643311690491952469520198469181251714 (-914402836665871574529/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665717515654802186073249724772914769157961273781895631257673593510985128228968193739556878292099554648130299526499208913289753732185803136700436719872072561808247657717428700506614250942448665599508747102733223990113524013903906089375286913585421 (-941271392827643290293/250000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 346 36 4 :=
  .split 0 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2077445006524147884634087574988081474840330850254715353653304095734874286836993560673185954888571317381830131225731086355246469426964216505905588538746626744860838749671725472976607283775354681381382079759403516266810462407939546854893411393687682 (-932696906684961314331/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1013787672025060755036380060249771446625858172795687008878231937935649047254313214987396204096713308518797825603822496974270867575462852041082658472022382321509742775443840971268896285142756320245241016774779939791312524832711506142284309535228034 (-1878869987698178219409/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103118138390372521731760869605354501606523220989675958290825179577212258781516879443819116737561592204310382376638636619945657698451170218862161485912062414492441272576567018575174663828155607400441075163244906481011868104499831276817026883580034 (-234365086337857236687/62500000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 1896180347740309797804193774540791846181023056367612203127340487945820125163432420978480099880673148777839836235846796160265079783545439461788922161042210665967037218313276038328584191905569893028402281041548627002096770371255421869738967146492160 (-1868185771600082465739/500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 346 36 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 705005051291809655699920126999359793438767119940203062199704043167084766417046793946894364766673532886773904247148744585442733571678402435285084344032405049678468059711476076286661892359830096030858619855921350145287930360050109710980597836833024 (-941386408210278225417/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2164048344476586884271545611064189256617042491528883775927554705739801471975018366232771852000670575274557911360532447063513862049571800493811898177694516809155560242093653113064216654503668991064823706213919713791656383758024065634512639970316418 (-940167152349047030163/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1077564547241624605551445559599442547021674817049318048400419087589088290167706616215317490477983570574256085657236952087445024795851624003934666156675231283827749610376728274401650407991358547464876363640134405908701328294946106369682855929106688 (-1881515287838705831463/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2825137851994869850026924782769814008269621486181730574257618309330946195556566196662697668218255484513015867240189526107240057293387541387389600911580653328588246730897585209988513109802792766742211269152739184779936407668625755877041177052590212 (-462784971145537617591/125000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 2747843270566181558395007397797377029148636145888922795514213326375245534034408424941374323792729059634308788051694437274380901038504644760749935797175043296623108572496148452131546449565063200810029312622674675499860112592732444979091905048404098 (-46272319866244919403/12500000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 3034661113147418680754419463211676889001527928270028078293064214231595353367963951976439176144954621576686607820779885853416421871033450182761683193179461783555042777171507068631889856422336758354508656055397097260832498144880719784387735214522637 (-90874486537339990419/25000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 346 36 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 731167552904772217736971155853905402226482618118164395838865302315811446960836317224669216919710527159135415565817980237806274740891501377838110978115165074310580196757620370713145345676911467514047205774139100263954960957049337048569761772806274 (-1880664944789813211771/500000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 346 36 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 934261337422005509813648789625960935129558958501036223935935423804486500255622540383245925089431076468797825839994921594490839445157301650603227555487866126303363534475393820687511819747724925799053169790568516358875181328781433351661282921525378 (-468282364942814997657/125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1267228820456380347606327991233908960533254290338408880067198438372835896611198837543994569549663836631875769360055289017472836659751040740571239665666355142904388765673128342369793641595758403679928181454651197731148823326292650902501088616251522 (-188223888623923429677/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1756283920263402104525460508242210824007902320082405786949610392661945659601406447763918475865614651954671684212651301525004676318671467616604890941981292398227908826916907033474999765443086061198714039844934871667438615510824323408344027203174656 (-235300303846384657359/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1021019289959107322728620220085156480530464988641134264756213454243991749412066002615630995359299514074288713434109749482439582180272959078657497176485174354379802317404323846879280380377620338673305794926561768580094060685732474266585730578985090 (-470523778115933547861/125000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 346 36 4 :=
  .split 1 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2270100535385335019675562353213657840049301159894680087535843525740185026551917536731840603081943156329859354724289639730273566382765475226623143816507177818110209253974107340103084780877274295600103913329956752751162965612873911633433153159201030 (-939731791682367568743/250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 856503407131026444284349390284737000749900824104149592745413096734351243086802574962359927492559994838507037382298888604443332707752546318176671519009540518933221244283720160629969712515834898246717389402316710693167671128679203402481763342012546 (-466097608874008096359/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 536811237565367924901917067355874178461389301711695018223740168986046172295610883296558878642935474120953809279047159217626617366695440498365850577148137447932634451043847641868459322071426199879712018287353978611408000613277446515859326863180038 (-470244641353130848593/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1772293406165844365293546151588673788568096386255068882125982372454036518785946390889825886919063121427891743972221639907503451984747325617796554266099739855324680134931450074883918157243981496884752076130694157348009088256004142004640073581625472 (-1856569246575978375549/500000000000000000000:ℚ) true))))

private theorem packedTree34OK : packedTree34.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 346 36 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1102157955661419026174811078411296719372155398087006070249554887895899477414047894006892403883606588215611164913270330453138231636379583626534995542918591160641039142134124882731256455830534362018306128933327055352156066797834919758342897155412256 (-941180418212342865021/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 562313371327093278307213198809091819253227691037950397305713599995046460557787858550112124812229066305476521157934669400906783057020657953250841309720478526089439171070681201951325942121453986125538484327033385707704373834444602888538860541538593 (-468407217066354585561/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 453120493526596057028311735750059145737851650612861209389082448645768106727315710473031929092009771289488887984995660594531466023907045581263302053952446342070558420124066746471120569339503708270558318291916212245742306620971484608269642127487232 (-469851408173874268641/125000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 346 36 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1050053361568817249785098378031975794878839854345106266151964610287358998240028786422736139226945719495513532399461087734228654967690609739370134544333852782583265996404228925145444467763725267375594444397485214101723375885917224632649339672461602 (-940514644117437581181/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 522853286119084982201421494547559441878760865780655226716557971616246494046096927728291789051851369363170799934364050793453796180969658358025598449547547070297851592428721496250886159451308534566672733186558344657653347699958772222872039062339849 (-187887521677574307243/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1119837206146807856174468835343138731177269745822674102779981264207891669850786277612300673704562064574497184960472091500628269619061463225596055409565590379302591700789948393390049002274923617280735465380908816338829343270423897782846634664751393 (-469330315429729835817/125000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 346 36 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2731945317623901478564638859314299930182825259962322786831809812146589349601430963140487028663342384980553884661470635489524342625292689847529779551010602877640430110879906074160635697328482705849864314517404128179441913717180081798391854907949313 (-117360972498719113941/31250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2053465993121707883180925430960556353490812616573329553465293401547940482886258014227407739050833112140969014811801595543785248042590692415476187852146688130126834369116160102355343854129389664991686529130249979647528347777338203277889219445809443 (-939788135152845913413/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2300933642498421957521678676580895938095459762390125297592408068366154435508481484900145249821244404664943817602313836808182429486481023600486822012741992802577828667841494524139959670522843329047928150277457661395350696201098086279008387422126346 (-940016360344516914921/250000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 346 36 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1593380290393783662249846383373866177676622122235628512667623908832255013739286980783902111419727584927604173226274452338500101942187219568760668705984322380484499380172735734158373077286834226083171878896397086564176538024805618690834384703103232 (-941269470460814710089/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 349613192001247257290500138569981442963140348924375854943835294686414321510506407781297817628010526357402068741056913446583117653479685593541825239699929719666940866135696643054329259161370686039395566007064055552225351550877647919198718962356480 (-1882771590704329029921/500000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 346 36 4 :=
  .split 2 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 346 36 4 :=
  .split 1 false packedTree36 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 944711079774788932594500705876484111127670850588516243670333778907424318057826744784498844541885898452985007748239012306802641580903578938562882838645039607967451880487539248392896252007141147878168273078611550534531064409302484404042776445235456 (-1881739793165194084107/500000000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 1060852210942866284927705153633612146698601805544199772411517788380882350835535392844729238457543283286998869748110727352242303693046719267414510182612530709011074115786807727632820779077366088164505781560413109009602154694661312960993113150787846 (-375680326128939897327/100000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 346 36 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1106987369302157784333737504952862376772124671663427087604028085259544303791214364428084411337528805288467810569331645531301601262657316090148612285909240803861179102771800828432521015514398382069327271921062821383080627186261903983233403281350918 (-937978469221153615017/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 418083229360509421620431734153543160782220677620620598810963093567876626354494087624475425309995521538373230954629542686686335425331692435254989849651151840721374164571027380584283902935535998952141493145783646423317117517602905766952717980393734 (-235331094422341455357/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1839248345620685539212625051595332023531699131313791027159756051354945886489350076395386239429430853997062784574707336797516076383337980052195768090013132033842189021027880336962754289005230619013108483589428830206447349010471146351223865431076992 (-930257848144359450099/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1400887346478260717831965760201541900725529264895918080957193904812898707675097101808154966057940285394143218137167818073676664362485025564129191515851885329343479066983015982108863118654785867998805131792372793265018624691134965079651886172979331 (-457960291401109845483/125000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 346 36 4 :=
  .split 1 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree35 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 2631652624181553617162734393230114296171981022064478738954592377309014282474621626621405178336116037109208474143009235526606095880408842558256908617425920862720385443801939270655946875081582239249839872021630556836538639276952064591588227106369666 (-940853361236269990131/250000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 346 36 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2726279198406493508407705395270416573808826947537042335756570797243441182268540636266004642866221767544476746050481658793590411393402114124681135989585467630603552853172043910061519156461106734814107550121446384237321435888061096073723383516704898 (-57845324002407514791/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759739972050899793055388109435985328412618254435636364104403059274707943561961494167056335122298880713969189624061307673798983610219109774527490034459526455740866049110361252717394435465412642026855186018570602462193312544149738819040158913892482 (-58808306218887465759/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2024921655915774847831438470886089212420705041387351554304613270618188021278116859558677106047524864193157623256944311145850459737899132729496245576442364029974222632925955123087028884985124849584654118117213019726416203604422044619648004311842946 (-93323172733235997/25000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 346 36 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2757118504689248708350341133684302982903037205373099831132961621069607131425419909451530307850975857573888661463019043934141093730639805510900622218366996352315544645483244911326251686855278715541191606967367738347594555539351911813214538736267392 (-92688035720621948877/25000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3023150010434826394570414789080223940063962325139974247267383870455786979966581237720097396277351997817387690814143021029058556961650185033757262046679092136662710737760127542495041132509036005640361250259660259550099166419417808296469033506050176 (-37183496494479127983/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 965438628686327188096714312312435393478967469003463250573455209214640470439231979248398377088089340556526013396159446284756181701750911676273113537166036150551606581211241583656203105416891577317051684504264976941190670480841953207421587932537096 (-939571089967870838031/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1619233120039588291950726695737332203438318145928204427270428787216675967581847412653194141453755461114827812558259654580063650796878887308766236367794550296251389668739794896513282978361701481089174574327790956055786688112634321732202465877049608 (-929299485542811219771/250000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 346 36 4 :=
  .leaf (decodeClippedLeaf 16 1341991457826565030055625984442101397447248350200364427805738491510105652497589966292968223627554827706369776479473778166969882300951184064977115436755007705007653338078856041601177999922657908271060921879339355280845849183847816043468476338409736 (-928950161057022159639/250000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 346 36 4 :=
  .split 0 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 346 36 4 :=
  .split 2 true packedTree50 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 346 36 4 :=
  .split 0 true packedTree49 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 346 36 4 :=
  .split 1 true packedTree30 packedTree57

private theorem packedTree58OK : packedTree58.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 346 36 4 :=
  .split 2 false packedTree21 packedTree58

private theorem packedTree59OK : packedTree59.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 346 36 4 :=
  .split 1 false packedTree10 packedTree59

private theorem packedTree60OK : packedTree60.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree59OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree60 from rfl]
  exact packedTree60OK

private theorem numeric310Collision239S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision239S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision239S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_239 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 239).1 (representativePattern 239).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 239 = (![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision239S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]]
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
      (representativePattern 239).1 (representativePattern 239).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_239

#print axioms solution
