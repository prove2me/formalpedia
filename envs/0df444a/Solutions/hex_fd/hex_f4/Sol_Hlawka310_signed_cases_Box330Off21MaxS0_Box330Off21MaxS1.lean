-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Off21MaxS0_Box330Off21MaxS1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:08:11.56576+00:00
-- url     : https://prove2.me/submissions/cdefe73e-b36c-4630-966b-7a469526c7bd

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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[932878330835244967057633394334508957918632486813483964108192237201274267731045703945236493911598926898353954401377247361949006995585315628384682373714065440114985796461856549516244756615765607475272547144004462817525512169314145756106663860185272972349430595603524844264413440116962078099749639929059701517642715326296351277668852004696330519152248633585634755563300779651299503576288298534118738449709191365488992,
  964353241219451356746932403420617655975656597023361348997672833772336097758482840424084665973973281239946522670386100802853821481037106642720887706480747740612740556407185449737148875989478028666116028717454215262083788360127028969122787443779688322046302596050778812334373482508468515454080715323174586781983085375389281429492704246874458789006886522186136999850678392292982777338906307735108606002024350185592105,
  831066761958936665446061066428641585031336812741311762502049737689401533306638976647187170454589754696719347832802992815802251320124670060178070189548896792664649821955544528857783010179520295641666662986275897709854604829131420569789149033570237492143830544373703513101277278053286374335306063718683554834330970162485014327311309964170406320201302833239655661614855978727337558017077077635501308443152568133068681,
  401611468908203214346156626968086439476532192180921960850450309261121808059796152251994129128034779400497213388741305840039717128971816046795293218802163577376236875146497920201652087227027079055636143318743964536143155317450558576653399710359700522668032363057775383616270620697438886856473670376648779746956852517924642194725782100853138865206106054023608827939693443300921661245162116222304506436665905834348210,
  919011185386081814502919790186005255133786858939729576600003865542624057433933666834490650665173234345695049918290230785902412146174498732044932476271156849421264157409246571679737396794684199968645507242061403420775385107003129667331635607456770198435680173711344979785726159655730615943040842737368197157847284487039963199474692453661410596733286618155907157270335030416186832404074846545357013920123166049863083,
  880519920846530897406285415860149228721876617699399047633519895429788768289662629296236065277758965867367521013401720085565147194591134616623306408663164205285577090710009978912252254743374316263854888123049753205363928568312431441164081769711507565760858552259691412661495939937475506673392901484513562956462751540495343850533893914521]

private def model_packet0 : ClippedChartReplay 64 93 5 1 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(204591/50000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983275810447/5000000000000:ℚ),(771263/25000000:ℚ),(408743/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(204591/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1993310325761/2000000000000:ℚ),(872627/50000000:ℚ),(771263/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1747117/100000000:ℚ),(1747117/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 93 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268990247539016090793780788303089987337236263775608005369593943118820219709998938598381591298371596458271981684330140398888680593523846535201837436602710920151909258121549148278505723050519590349076658626498319275673904879093624265022032228286720 (-1882557825401757343/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268374367846573248858509867167660473521961546152031568742767857456896999615930733692972428373636717268403321207148991400500342468339900882638476904992967105510985639713815598629796661328374824937245435051450109034747647713665579540749336820220160 (-235275393095654567/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269648166978704097525484592361057473328792828928377780070530233615012785823097968323588724797219539478236024233233156316321495744075518755172502440653259824798825274486308318898398855772209573730914860833553358195469462247280386706053897364865280 (-1882936733493451507/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268758690319061870264696534534605952394125323283139022783600714197116123693033319603910030936830444248510173766503242730116709451096331167433050883438238316109217256010766622436309682169761260135985018580466499023479645888654003791035152121147520 (-376484894878486303/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268448080662374223627400431737180682869451867369134082151616254539952067185725317392971251878661996535936743884104356504610990890634412594638528880135696985138765729089134061534948883621450263789914703632214179133481929490727563532552884491026689 (-941122818315195079/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269857245696878704892556835909589838749449281082317586108999694814481587364954998157448888272642934740131428588117930633779544012153673879542102962088564895432121261816381010927806678291898133760366268669066305275087762893371972190313279773376769 (-1883057159351642893/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3257563041992393665677337660660492574889786847621487224173268329468949531492045915939578693953527770144165797057447965219374497382194374315310526395256902476720743623658177460608638866092342682074606348182806577046886631751646163824916190229070082 (-2344971359734569/625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264042658970613683421509712434055003925922783991081357669503369931623081417520469867742687790779671531155442981179973650802449550948621087071690981301765144703136910559369232908644514216868378535549991934023021716905013627651940728200600070553858 (-1879708604561682243/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269039398098527041862736921309360806364149138673499431187639668341158023449018573684035698872847539273038808286602651133856155281100293504988790204125535704886204316885025587497036251402177303318186932610494842197530503083987623394771872197341314 (-941293063312535321/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268565239759713988781775397490197291543557369826488891077901345902956585878348887032843393264727523245010671632963652505238006789126378675877409452764887666355989369562880111286332510055324217434090660790367247817089029604470958173783960520069250 (-941156529672499771/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268694927431047369594509371591220864639679424854325249842601073818372087920778978793110346779992397757204968657490593278074328173991394534445398565561784730969068559058674437322388961865330213179449325589210332454995293001013032582838930531311746 (-376477547276288687/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268274191348491680488851553626778917563556720690782101760649187643199438036140537267066262852311361294987781307762047016433103651099312987422273411939120177849013634435473740463186806391609077383417413823825350158291121250420667831244671227568258 (-1882145447322776073/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3255635178366418479412754455643581716307648163074263079167815473964313385336532949281734544993579244595422464032875699204622040980706392775363186509335779244134207846115762411252408370992776034430335067177952329643521573083024109162123190863323266 (-1874866840543813807/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261201746212099091594846261089644237086832518422334621734815960918287421221516035148635567323800625280902225388982459116918279771032217147869668200330743546808451923384453542952741363212828369600556671385250684148989496665905509008481098573459586 (-9390363001483179/2500000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤93) (j : Fin n) :
    Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough93 : ∀ j : Fin 29,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h93 : j.val<93
  · let offset : Fin 29 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough93 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 93 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268990247539016090793780788303089987337236263775608005369593943118820219709998938598381591298371596458271981684330140398888680593523846535201837436602710920151909258121549148278505723050519590349076658626498319275673904879093624265022032228286720 (-1882557825401757343/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268374367846573248858509867167660473521961546152031568742767857456896999615930733692972428373636717268403321207148991400500342468339900882638476904992967105510985639713815598629796661328374824937245435051450109034747647713665579540749336820220160 (-235275393095654567/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269648166978704097525484592361057473328792828928377780070530233615012785823097968323588724797219539478236024233233156316321495744075518755172502440653259824798825274486308318898398855772209573730914860833553358195469462247280386706053897364865280 (-1882936733493451507/500000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 93 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268758690319061870264696534534605952394125323283139022783600714197116123693033319603910030936830444248510173766503242730116709451096331167433050883438238316109217256010766622436309682169761260135985018580466499023479645888654003791035152121147520 (-376484894878486303/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268448080662374223627400431737180682869451867369134082151616254539952067185725317392971251878661996535936743884104356504610990890634412594638528880135696985138765729089134061534948883621450263789914703632214179133481929490727563532552884491026689 (-941122818315195079/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269857245696878704892556835909589838749449281082317586108999694814481587364954998157448888272642934740131428588117930633779544012153673879542102962088564895432121261816381010927806678291898133760366268669066305275087762893371972190313279773376769 (-1883057159351642893/500000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 93 5 1 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 93 5 1 :=
  .leaf (decodeClippedLeaf 16 3257563041992393665677337660660492574889786847621487224173268329468949531492045915939578693953527770144165797057447965219374497382194374315310526395256902476720743623658177460608638866092342682074606348182806577046886631751646163824916190229070082 (-2344971359734569/625000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 93 5 1 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 93 5 1 :=
  .leaf (decodeClippedLeaf 16 3264042658970613683421509712434055003925922783991081357669503369931623081417520469867742687790779671531155442981179973650802449550948621087071690981301765144703136910559369232908644514216868378535549991934023021716905013627651940728200600070553858 (-1879708604561682243/500000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 93 5 1 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 93 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269039398098527041862736921309360806364149138673499431187639668341158023449018573684035698872847539273038808286602651133856155281100293504988790204125535704886204316885025587497036251402177303318186932610494842197530503083987623394771872197341314 (-941293063312535321/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268565239759713988781775397490197291543557369826488891077901345902956585878348887032843393264727523245010671632963652505238006789126378675877409452764887666355989369562880111286332510055324217434090660790367247817089029604470958173783960520069250 (-941156529672499771/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268694927431047369594509371591220864639679424854325249842601073818372087920778978793110346779992397757204968657490593278074328173991394534445398565561784730969068559058674437322388961865330213179449325589210332454995293001013032582838930531311746 (-376477547276288687/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268274191348491680488851553626778917563556720690782101760649187643199438036140537267066262852311361294987781307762047016433103651099312987422273411939120177849013634435473740463186806391609077383417413823825350158291121250420667831244671227568258 (-1882145447322776073/500000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 93 5 1 :=
  .leaf (decodeClippedLeaf 16 3255635178366418479412754455643581716307648163074263079167815473964313385336532949281734544993579244595422464032875699204622040980706392775363186509335779244134207846115762411252408370992776034430335067177952329643521573083024109162123190863323266 (-1874866840543813807/500000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 93 5 1 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 93 5 1 :=
  .leaf (decodeClippedLeaf 16 3261201746212099091594846261089644237086832518422334621734815960918287421221516035148635567323800625280902225388982459116918279771032217147869668200330743546808451923384453542952741363212828369600556671385250684148989496665905509008481098573459586 (-9390363001483179/2500000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 93 5 1 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 93 5 1 :=
  .split 0 true packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Signed330BoxG15S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG15S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG15S0Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩

private theorem supportGridValid310SharedP249D80N128 : supportGrid310SharedP249D80N128.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[865405200464663421530453939713156457480133456559308517532376226495078608559835254740436923273689395031338728062376282417704671366557130221671688691243119803831441297951930751969165291927188223645189625511604744636793584200666720825169272685718761608318689704947056814205978916658329559017855035097626992551357082425696201861436339480729245279510978568903552420963585452398006884621306790408646977667223121817531388,
  932374948092380120006840594428559254350771855145985023450831319146654033050174470565050981808170651125382510936478240608766272687452415854525947922619050387484793949461924656094048720643250292126821630668136882496720224850321488233699508178272222576729133518577998835281312261199082625270305540606958354904908173214460209252017700697897335482017519357085640072738770031175196783255436190500584705762666373238184672,
  985080507804496541837606111234748120044275726872335963828442812293312807721487363761350621646611699558315332156991992366590569357480393541167645988039415901392723447730241399227952785239620177086680612538019782633555126835652779443818374375197485993048523059219958982335162917862532210144971555641893582340009653066048490639337934437421228409358836507818074359768323228848806649192725467193768745915136720652359920,
  401760811371775217218202435099037260883441754773459834911034299017558381577545634739785691429669949589646558077522457216637811132624862017119619681063709118889979376750418147368369988389401911370846513789915898234108001746857476759579701142384674271989438675702958007684016604249122212397013539437620882952217512798326636302161176979077707741852929544984601944221869143370824089453371317465465724745189595026270704,
  5213508310515109825401780977428114633107915049255876090708905972547654170597425067885402073579872059904783923471907506202144397186061861960202697549808666720021355683909738049750774086031473886818379553565810017132315197756263216017808179516324943470192634661103348935044734712087826962528876791972295557239567677026455138003337517568012159512719819768625205258618940455177793903322692889]

private def model_packet1 : ClippedChartReplay 128 79 5 1 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000027/2500000000000:ℚ),(25193/6250000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498343085101/500000000000:ℚ),(381769/12500000:ℚ),(402661/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966861705697/10000000000000:ℚ),(1726799/100000000:ℚ),(381769/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(86431/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 79 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280253122995571846431824954713624538852538881229637995915693827033286107278138960158522551887634553192237479240072174244204912656046600433895924375687229506446885424630147454658879502579823294638615921177585170120641384756542803129343810493563136 (-1819031293862604960428403/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279585826660587471023664289488733476246339737510354714477294585608715546342896803230865654458361033243357982112065315468025663335300898473669054924334942857130012483997865181225114614221072453971502346351189533794278931987580234958483900175302912 (-1818661248536453020107199/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280887105305323482940287903060326700479650369684433772062347046262796958142351054690056523232205232714858395447251788278358297974106705812510518035449427131652022627561183093261033514504376036039214316269989525049837338027210961577566982185238784 (-1819382904267658226374431/481468750000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279978171587941508347114874349404640840828127755430784550741720916786045223627351865016222392465652121393677236379729545664991707910159442717899449066329791202431171514499742729111171088821514958202824588634140743827614395293979208277928725528833 (-227359851648246252363849/60183593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279751693519605572325470262887769884560583218572231263214115582090580103801000156202991441901018499953261847415244841963264120802431676406266426962805742903371568953902913115649019788564195990522593251034826440938508740409207905817456805296029953 (-363750638490846138066951/96293750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280960922308849296614890012857838884487913440207081092271321199397487418227572017186440121171177393929781755056043978525830640586344025234997518119617501560330973601516851929573219661228576453664590068010025035133923833454632406945432603021885697 (-363884757559468643160701/96293750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3271765339701937310918450930958717071920895620310452604834729130713192164040870513398985912295189932970296105123265365527454107724730771507931395795745135629938992436870424547292441388435984752715462748149587421935722630365883959145186373610848514 (-7257297910460066115432531/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3278088466716435783383909241277570859878355550382618784913766506950034175783738900400193439421188526100657476093226413689947864337231630537076538534998189251877101680912685453056830853478986790077753758334907621237119702830972605952497740283461890 (-181783090089338757757519/48146875000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280192329457734901231142903303865106010834327379978523349165652572875694020687877250253702826761201148840932806383909921868304324187348013519116232071858298643400468704261031318945337260470623883008676774793483282439147885039719172021263665180802 (-7275990308162189550935919/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279768311461825061182199924433480741292903264487376906872207865600545510217715325417813421394107888507690709220445419896252905695994819325157751865301089512575684384506356487025403291378047678799247467203164243620290651280940732937649446517059714 (-7275049655691359444781771/1925875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279814440577296465223682158150477932996633855000933016467009909727489187515201582620261396328409578372163139331187957390601261504857789060368120615734805540570074689847238100204105736310030846075580432292002742119658670987110844978593935319642242 (-7275152058617605432894271/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279589290902461132676734351921347935790196035504253417953850066820120278919645072674590241870746776388316369987685271465216897751044941310228421471052275309265206650873619532773309733131484861281160654377305633579223269336157537205880457158180994 (-7274652518163512680881771/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268560473171272216178933211129315842542495964000781133521038095313776178250853187586384674673753742207518530052166311336863652434434539850606384532954768956315161613439809485448312131862184018001426496879804240152404627065918410620927890783101058 (-7250189006384715084893511/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276352386646200369162250219328359252906490514608691380104703382596521658858087746453303388444615222928788087716469457397386096458430428108279921786604074515357212323521922970483712413565849129262898882160596492401463369822088339860960716879335554 (-7267472673392232730894749/1925875000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤79) (j : Fin n) :
    Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough79 : ∀ j : Fin 15,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h79 : j.val<79
  · let offset : Fin 15 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough79 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 79 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280253122995571846431824954713624538852538881229637995915693827033286107278138960158522551887634553192237479240072174244204912656046600433895924375687229506446885424630147454658879502579823294638615921177585170120641384756542803129343810493563136 (-1819031293862604960428403/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279585826660587471023664289488733476246339737510354714477294585608715546342896803230865654458361033243357982112065315468025663335300898473669054924334942857130012483997865181225114614221072453971502346351189533794278931987580234958483900175302912 (-1818661248536453020107199/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280887105305323482940287903060326700479650369684433772062347046262796958142351054690056523232205232714858395447251788278358297974106705812510518035449427131652022627561183093261033514504376036039214316269989525049837338027210961577566982185238784 (-1819382904267658226374431/481468750000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 79 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279978171587941508347114874349404640840828127755430784550741720916786045223627351865016222392465652121393677236379729545664991707910159442717899449066329791202431171514499742729111171088821514958202824588634140743827614395293979208277928725528833 (-227359851648246252363849/60183593750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279751693519605572325470262887769884560583218572231263214115582090580103801000156202991441901018499953261847415244841963264120802431676406266426962805742903371568953902913115649019788564195990522593251034826440938508740409207905817456805296029953 (-363750638490846138066951/96293750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280960922308849296614890012857838884487913440207081092271321199397487418227572017186440121171177393929781755056043978525830640586344025234997518119617501560330973601516851929573219661228576453664590068010025035133923833454632406945432603021885697 (-363884757559468643160701/96293750000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 79 5 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 79 5 1 :=
  .leaf (decodeClippedLeaf 16 3271765339701937310918450930958717071920895620310452604834729130713192164040870513398985912295189932970296105123265365527454107724730771507931395795745135629938992436870424547292441388435984752715462748149587421935722630365883959145186373610848514 (-7257297910460066115432531/1925875000000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 79 5 1 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 79 5 1 :=
  .leaf (decodeClippedLeaf 16 3278088466716435783383909241277570859878355550382618784913766506950034175783738900400193439421188526100657476093226413689947864337231630537076538534998189251877101680912685453056830853478986790077753758334907621237119702830972605952497740283461890 (-181783090089338757757519/48146875000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 79 5 1 :=
  .split 2 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 79 5 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280192329457734901231142903303865106010834327379978523349165652572875694020687877250253702826761201148840932806383909921868304324187348013519116232071858298643400468704261031318945337260470623883008676774793483282439147885039719172021263665180802 (-7275990308162189550935919/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279768311461825061182199924433480741292903264487376906872207865600545510217715325417813421394107888507690709220445419896252905695994819325157751865301089512575684384506356487025403291378047678799247467203164243620290651280940732937649446517059714 (-7275049655691359444781771/1925875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279814440577296465223682158150477932996633855000933016467009909727489187515201582620261396328409578372163139331187957390601261504857789060368120615734805540570074689847238100204105736310030846075580432292002742119658670987110844978593935319642242 (-7275152058617605432894271/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279589290902461132676734351921347935790196035504253417953850066820120278919645072674590241870746776388316369987685271465216897751044941310228421471052275309265206650873619532773309733131484861281160654377305633579223269336157537205880457158180994 (-7274652518163512680881771/1925875000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 79 5 1 :=
  .leaf (decodeClippedLeaf 16 3268560473171272216178933211129315842542495964000781133521038095313776178250853187586384674673753742207518530052166311336863652434434539850606384532954768956315161613439809485448312131862184018001426496879804240152404627065918410620927890783101058 (-7250189006384715084893511/1925875000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 79 5 1 :=
  .split 1 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 79 5 1 :=
  .leaf (decodeClippedLeaf 16 3276352386646200369162250219328359252906490514608691380104703382596521658858087746453303388444615222928788087716469457397386096458430428108279921786604074515357212323521922970483712413565849129262898882160596492401463369822088339860960716879335554 (-7267472673392232730894749/1925875000000000000000000:ℚ) true)

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 79 5 1 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 79 5 1 :=
  .split 0 true packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree12_packet1 from rfl]
  exact packedTree12OK_packet1

private theorem numeric310Signed330BoxG15S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG15S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG15S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (91/100:ℚ) 2 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (91/100:ℚ) 2 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG15S0Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG15S1Grouped4Support16⟩

#print axioms solution
