-- Prove2me | solution 1 for Hlawka310.positive_310_box_0_diag1_max
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:37:49.682478+00:00
-- url     : https://prove2.me/submissions/8737b16b-3946-4772-856a-76e5abdf6d4d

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def positive310Order (cyclic : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if cyclic then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,1,2],![1,0,2],![2,0,1]]







end HlawkaSchatten.MiddlePrimal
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

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩



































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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[407459190392250166936921943409252125217979848639163371005484965967413172782199556503959925556202549274344096403744840729109333692117918936444263565616064180484464247427475205344867573300787798799288384691534182778394039712671509192844994347342376331293378889435199760818391988683946244546997759884750617664949270306876232105775850830171051667271663605087983269531056661106038605017489372713936662036634987382737912,
  411530376872350337822778796893734961581924818300512198465002807654279683794666715983351184968239387439878656591031851290251153239584299386149520536882071551858376155450018297767206815649471138456274481579515332949728288197236244122695728261093152874937329853636161928961459112955936695759899698283800138639659821964552507138740360141657435364347779758754723144013468812566205006776870701462948032262020545024309844,
  977927134756898085272803723432013189838446792305022272487042604080348555966544099780729042261167472926155704081318142157666411115164614540043243905367941008391039714297367046614624296583118061727705467424127366878225093516317154583228194269681604950027529861929940109119043497411531673384594531995264691534802576036854412820657499700952498942070984596541780902136703275708153230680256632649171736164545688355884917,
  878093684323305442120566279016209495189617472450061148358283333090965252933857330941850340912097678457002748267091530037490352517330786108147995945039714172010212025082759422057876923038717229768017020921818310592844360490692885087961020448130963520842490327256793899571060841762081923108276846353319854614357470362818506336920210632133852281352825442598139299897854087898954257675344678578661946851767275789616577,
  978592532916059176522210168874381734953525168305796707534407022337812846308385781940199364962799531766776587516023350338574956624745538726797726819606710680067948630217041821928188893474561446072126314289696495921458771610953919221792935296319719241011805578324135428298797275236353377130783336233828583553972472959110782413139697059471782184735690059755528584927033032867090679983546172103338434864170199505846510,
  872382138995617671001903123716293854107683620101016233282962130028131347553167528249567890887469677580428909039489856051145156667793548260570423498243198229181570711810038201648456312710032105124268695614410071575879271735277167562221594438933202417384059602943828761503590781984894976244831067187050111221652640421059524380656545005159472125650141415758008232376114959113485073332530620972289484478351096437213778,
  885492748160640209874040485343013681973144171423637224135294524957981686609171622972392333931063040551856229200037545041633284313177921224143639387854882179217117466108022652893866178594915921045210866006167513991583341532288644926798533144186750051656409132787692516273836630879751164117561823458935678861303670050962076447528128967781006988364138285143571798343762587508523769824172063300882681877193237440387665,
  987127677688151321875375949041389226337519743978146184297481958039811785415758996334313220831558431065606817681558758469444012417803546071278721653708865006004059384526904598388837915331036585311866488057942267755105782221363384488645230258585385580522891279876213698032055609689144482106747154573018846339436770450980482352081109853656048322233484272455735219212770578783546171705810105383124800530923869153127618,
  967396099523397773605042239462369273346760738280615330679232557211462256746509877092636369610310857793352188529074113967174701575431417177553066434097457579329295565355409483921599830245058166761929474857376998453762540485021082949900230009097581237202848687014120423542770621518210094705305984543741935719570913403102315056186275195855607006307144582515191861139186208146777733550782400036481211335936561062871179,
  21112311405462725686357057841191050217035103495410909103406507029536111175501950162688193703716165137653]

private def model_packet0 : ClippedChartReplay 64 148 14 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(622910075769/625000000000:ℚ),(7711670859/250000000000:ℚ),(591377337/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9962748320719/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(2238415287/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9962639478241/10000000000000:ℚ),(7711670859/250000000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4970442724043/5000000000000:ℚ),(12849059101/312500000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 148 14 4 :=
  .split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3265165359853817974055375252491313633372359237665020611115144588937246287397799131567530937278905632357970336770550753549746447475032379108629146874612860847957779815312517018955618474911268367141883622133502167392455303994069277341470355363364993 (-58761097745004441/15625000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266514695086946483783032676132482559625748131621818504853939265213572416723899925764749322866568448460719409137701518441453322530067281418685687731224329024275266911801832593309963387871693222862650193646768322968798693569691529273699818412449921 (-470283049740430839/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265870997271791464738136328272000420718902602480747712005613411213028018979859287216325708816186222047429180260649766652453434362877280559594133601542184125015639544366931876444860358109628733838246710270687680439497412056307906121579614500622465 (-940380760660533153/250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269680439126681668034256879683279272503393668699176268950549064375863510598412827956719536316677824437380078596454599006191350450545369897829015761596041594463363321555045825429284791792202573084123783911265810620838354946862828494129988464705797 (-1882955323806932121/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269464041220789684964217877756509495951550293181051014729104590377390255664780034008009584316273615039233526301356377439889929678366662615388979239975673666582990327021949690013993604932219473251799610480671928060839692556374086910821439376957571 (-1882830728425910241/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269760507393739619504477929646899818263685557043373994287075054608819492965568326137894342853990473535889356647011191938870117604209754368522739817738453125506451879122925868551374637513470995449392550425117904639282465207297200354719744382632201 (-37660029075378879/10000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268673438712659961865564967248323981510259002202794569871718044739560240529951071374514634689636774548558051492399315801815404184238248936218470538352020754865962463693156864483407075579856456066133464264267429962460689992032444216640225121349762 (-376475074959475947/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269319767267885024903486542667011730859933326712825682514673448123327373578936140332506833123870272313269484981485936330344964946942390801720340214319220259705267261113520595109768844119145639276123542206194847742736452645709344389438620940796170 (-376549525096521213/100000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269873446888196324191156091902788032851653010458855420119879674848765795387775768850672638687735269630836346181790131030644344390151903916374005268295679396383509522145177039640407180884011758917198774682993926937841247615284961985864290577318149 (-1883066460391504689/500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269831016436980727104192104300143089929370570996246125983348497067912658835717405326645579185451825879854726698889669283630238251557069948128200130223485902531870495925950869395190601844366453514454191873831821517892223138485030748036377612288261 (-941521006680568443/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269541504794709448255635653056197923784138562970468956212264292899306104986505364758571065280393601133195531071991353738226576302663470267860781941477345361718550062419708718228875076638586037469053674132602007510662941091120006326192748954308739 (-1882875298774980459/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269826041473087364466065274675213638096995569442215954165212833434417503551226676349962211582981997979035883024333321420071550143299333816239330821937217316963518419685055589525387120521465631595342891765513403634169683339834098610511264954089739 (-376607836391845737/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268968524398246410132575368266411389925127967661420611857675456228783153286832482078637561703074657725222414418874757425579402463871565706888597199038134132512315192857707040331819145252325758439596459396257656481332012193415068368918509271306370 (-1882545338988355527/500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269743472700617845656476075765562276084488751543812334135525554460273923253265336383974280077839045663222048752808958001870681067348323694575029962732860408387534380368833336121168228760854692278062645345691291619851300300615278928589867972460810 (-1882991603572992627/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269736518169939694893277566695337179691916917060592782373701564044831813028004248044688364817996732190085546352176387742165637603288991843039841655382656505233415128317918284486550329609476890357882422892386475093442557000633032617519170193359114 (-941493793091955159/250000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268380671203966302694368951102282242789453549192360985997801373287477604974985928056105119853849016377431128422055024156264027771569896819275564820547536766692034461417248200649338370238060407463587940239123552830415699900437265937281766620299525 (-1882206801668965791/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267930241619639417193857759670008511735181992604120563202368706581743339939282591840599364097664534391997265862012219498739214734928251312795705627706224650870600071460550158910896396682680884017317678760457091280889430606218074226405475230843146 (-29405427896529741/7812500000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269069716726652136352056878390279864568652155469230166770302625314641192506015426148603959527425328065608013304330750425647570572954411507726978488817767629184286685165896724284407398477248056233316385260861240486825258282458252795870535586054405 (-1882603580903640729/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268930105174463324251528026564320768277461036842987892339496023465070555032351613222780654873272335065430606755528196981852287445065820498432910597893886703447864011107402046465313981453219731128463764306830519766653659147546953753008778914988298 (-1882523193629613531/500000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤148) (j : Fin n) :
    Fin 148 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough148 : ∀ j : Fin 20,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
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
  by_cases h148 : j.val<148
  · let offset : Fin 20 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough148 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 148 14 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3265165359853817974055375252491313633372359237665020611115144588937246287397799131567530937278905632357970336770550753549746447475032379108629146874612860847957779815312517018955618474911268367141883622133502167392455303994069277341470355363364993 (-58761097745004441/15625000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266514695086946483783032676132482559625748131621818504853939265213572416723899925764749322866568448460719409137701518441453322530067281418685687731224329024275266911801832593309963387871693222862650193646768322968798693569691529273699818412449921 (-470283049740430839/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3265870997271791464738136328272000420718902602480747712005613411213028018979859287216325708816186222047429180260649766652453434362877280559594133601542184125015639544366931876444860358109628733838246710270687680439497412056307906121579614500622465 (-940380760660533153/250000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 148 14 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269680439126681668034256879683279272503393668699176268950549064375863510598412827956719536316677824437380078596454599006191350450545369897829015761596041594463363321555045825429284791792202573084123783911265810620838354946862828494129988464705797 (-1882955323806932121/500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269464041220789684964217877756509495951550293181051014729104590377390255664780034008009584316273615039233526301356377439889929678366662615388979239975673666582990327021949690013993604932219473251799610480671928060839692556374086910821439376957571 (-1882830728425910241/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269760507393739619504477929646899818263685557043373994287075054608819492965568326137894342853990473535889356647011191938870117604209754368522739817738453125506451879122925868551374637513470995449392550425117904639282465207297200354719744382632201 (-37660029075378879/10000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 148 14 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3268673438712659961865564967248323981510259002202794569871718044739560240529951071374514634689636774548558051492399315801815404184238248936218470538352020754865962463693156864483407075579856456066133464264267429962460689992032444216640225121349762 (-376475074959475947/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269319767267885024903486542667011730859933326712825682514673448123327373578936140332506833123870272313269484981485936330344964946942390801720340214319220259705267261113520595109768844119145639276123542206194847742736452645709344389438620940796170 (-376549525096521213/100000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 148 14 4 :=
  .split 0 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 148 14 4 :=
  .leaf (decodeClippedLeaf 16 3269873446888196324191156091902788032851653010458855420119879674848765795387775768850672638687735269630836346181790131030644344390151903916374005268295679396383509522145177039640407180884011758917198774682993926937841247615284961985864290577318149 (-1883066460391504689/500000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 148 14 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3269831016436980727104192104300143089929370570996246125983348497067912658835717405326645579185451825879854726698889669283630238251557069948128200130223485902531870495925950869395190601844366453514454191873831821517892223138485030748036377612288261 (-941521006680568443/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269541504794709448255635653056197923784138562970468956212264292899306104986505364758571065280393601133195531071991353738226576302663470267860781941477345361718550062419708718228875076638586037469053674132602007510662941091120006326192748954308739 (-1882875298774980459/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269826041473087364466065274675213638096995569442215954165212833434417503551226676349962211582981997979035883024333321420071550143299333816239330821937217316963518419685055589525387120521465631595342891765513403634169683339834098610511264954089739 (-376607836391845737/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268968524398246410132575368266411389925127967661420611857675456228783153286832482078637561703074657725222414418874757425579402463871565706888597199038134132512315192857707040331819145252325758439596459396257656481332012193415068368918509271306370 (-1882545338988355527/500000000000000000:ℚ) true))))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 148 14 4 :=
  .split 1 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 148 14 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269743472700617845656476075765562276084488751543812334135525554460273923253265336383974280077839045663222048752808958001870681067348323694575029962732860408387534380368833336121168228760854692278062645345691291619851300300615278928589867972460810 (-1882991603572992627/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269736518169939694893277566695337179691916917060592782373701564044831813028004248044688364817996732190085546352176387742165637603288991843039841655382656505233415128317918284486550329609476890357882422892386475093442557000633032617519170193359114 (-941493793091955159/250000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 148 14 4 :=
  .split 0 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 148 14 4 :=
  .split 2 false packedTree3_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 148 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268380671203966302694368951102282242789453549192360985997801373287477604974985928056105119853849016377431128422055024156264027771569896819275564820547536766692034461417248200649338370238060407463587940239123552830415699900437265937281766620299525 (-1882206801668965791/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267930241619639417193857759670008511735181992604120563202368706581743339939282591840599364097664534391997265862012219498739214734928251312795705627706224650870600071460550158910896396682680884017317678760457091280889430606218074226405475230843146 (-29405427896529741/7812500000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269069716726652136352056878390279864568652155469230166770302625314641192506015426148603959527425328065608013304330750425647570572954411507726978488817767629184286685165896724284407398477248056233316385260861240486825258282458252795870535586054405 (-1882603580903640729/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268930105174463324251528026564320768277461036842987892339496023465070555032351613222780654873272335065430606755528196981852287445065820498432910597893886703447864011107402046465313981453219731128463764306830519766653659147546953753008778914988298 (-1882523193629613531/500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 148 14 4 :=
  .split 1 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 148 14 4 :=
  .split 0 false packedTree0_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree11OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree12_packet0 from rfl]
  exact packedTree12OK_packet0

private theorem numeric310Positive0BoxG9S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Positive0BoxG9S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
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
  apply numeric310Positive0BoxG9S0Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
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

private def supportWords_packet1 : Array ℕ := #[957886138496263846774406893366040305557087116018294463173712773311840802218212722654217043698601328311545854467577228915000454136847600720803612766833353534301316783866716994266940325626799741327605426045022684475513246760339191798021600943647279373534419581111587147184504806092679601431247197575425622292213090184596992145667924754850729463384594651697015527833491432427965992470165505494802894481610284633114161,
  981995777544185623396967072611254454982650945573934930547432572032231181870611657410744142364267251645449581317774059487842138255671176407109189957511232907521922498905269776441603177564158367265221548581385225891045738562922475517643513373014749437407842317274365319403974501130834432235777539415859301533422871261238752205070113033199137081376494869913402808905286017438004153566996686741144526838652870028802165,
  974874098306557231097586436139897972549108367778846389211443115232686429000565887146141373416004295296061030535749504252176953624765224375687346289996466292595189914693119152208903546910938915227590871414786521033290523835790198605575402202725721204277322467237339513269591792584470073169751495534961524396040951164485429446395756804775795666530733749969849183804741963986449088012851736525556943384473950473748773,
  983390188017933756481790949373232294677997127833950825155251614646460043963144608684778158136861176001161780560423193262220605844778217466852409516917090472084239509313847672819055819783201205229832302472994281326883013104853099621110303717654143582649681953271819793138437684877813534135068032813451022727865060501354454960754734274514221428474376280191431840338104867510518682985108393390159144477977636617051214,
  879929580755754861437805997428767816562841558183340102824621014177019557601433502187311466220797639296288663349112053523676652181584407075431385298937603019276832335852315900750992632674126172119013372903153724267258343752602102497375065246528355427042495409406079438517569349085575933341546315051959930013550170751166186940549383354980331663965190525565729112733489143599074340662853884963611476013541083950639767,
  974495290936114438028534384952534065498784549468848458842224347799947728555391248244890628330782727616057094814852658746464055276476454904693642693777415897262862350661314044786436913630144988821431442319141180940867688621563355898323963154338857142187171255547305106172874529117425350575060630960966445691070213615611932663176472915496359788418034266424038234030435406006553415281611446651571085841909310430685627,
  862072954751998638536701433497402026363918242048270786485463275774773222434536312755146831405805623648963286953507305961627721853168895289323649700472504768385586167668496699344527047042596228598465106651083970616890075783673974082432917052093182373777148165587070486972899380084177419373238091775679473767370428472893023492534571446975888465611582517851029986227615561633377698896791403853589929862318977130734540,
  871632674154958122295539239409310278487765876314850802645549553318856839157429266303843473331193974976121125108524925722004803202019903034816464802873857847743586081475668635146216148760166587829629381667362294895128213739885181865241589921364875458052731865587182935698427646819530879107506048463749984207951650075464375589061894613217950355463800986877795556667365741821920572703455599941054531317567735837347301,
  978983509466418946602108407380721064060815432229382979866967467838327131288860355994227544497671161502408631415967060204728126766214082203444199733390645468381763037063350973779759836939649000787527775991034884293898794928105657043003683087658552474832894186043948320995273585038094660345171073824479053261116011061647077651420003891987800747191144921811965716089520643200985509038072664016147173295382322602436576,
  414437505241285734825715270404265641544369283662233627017317375227096617604904584477874424312220475012826461898864373670961836567360017645927679738218829865145079153992510734925117145068493334353145503232614987620760091166600604414599073692291194736183499207748657303341480842793589918239214073626681556731716708737515404015913243380663836371070470706318995730308338647392834018769241747451835761562632817560201762,
  417953652112086822197856598619351307738181734406600906753493692406630433566501799358300373634948126389029503942084600332149990721294275054035504900916981977828937929984978739021948646781295820243321357255431000084374557737672596143088776352221933728772600393410909585329928721023739460059337234505483492813679805568772584228654620562681513674548788024306259399581389408019217316860907498319627192645704003110298399,
  969322571680904653297511038053410020813709838537708686951423105760373325438187594130877348222377236341053478005508008779907554031201947189670263290630145779518320826176943148764733567268809449213991581385732870006804464400729305316854257464911030064423600409157794568328816229357397385500395862872170099709348653781109585323722762029356571162918163744334556101414587034304870902814166687117551325835906316882503630,
  971193917579502479182940019146959684004428096528614448549391998770725138624276266260910577954858339921825679039533245749909927562750959492344730791642284994969225985128237605614707774185979249889756003388970848129761372825174883656081915676730818853716933491816558270566026421148282520412365240096184341186437525253570738692861044541118681654992405935894581598253221612323593789931272302004835556020612351210337829,
  969617062136241888025141258095822152130776564023546800074313752481032332401997303671599348300216131987785517046570190136518290152795180658593989122775671114682385550947371296931629357696147002687547325293429356040966945855171996613154398466743300615085266068744319127920675219207120104640670642198996676628402292696853545310043774768940202616337014900352497096345869469166277499836439192131764032362412231406757492,
  4341009869457417183681078590741243027717761778145769437334742396613163485728122989913252742446170667675197024025841947392587624128872237332786716459820527615914309572491369896295405]

private def model_packet1 : ClippedChartReplay 128 231 25 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9967784153023/10000000000000:ℚ),(37037106221/1250000000000:ℚ),(273756811/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976629353393/10000000000000:ℚ),(12250680643/625000000000:ℚ),(33992993/5000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4969527658201/5000000000000:ℚ),(619383991/15625000000:ℚ),(33992993/5000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9964171366259/10000000000000:ℚ),(18501904831/625000000000:ℚ),(66045211/9765625000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942845849389/10000000000000:ℚ),(24753129019/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9960689719963/10000000000000:ℚ),(123446823/3125000000:ℚ),(-219743117/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4982035738291/5000000000000:ℚ),(37037106221/1250000000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9886346721097/10000000000000:ℚ),(123446823/3125000000:ℚ),(4912251301/125000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9939166469507/10000000000000:ℚ),(24753129019/625000000000:ℚ),(66045211/9765625000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495082020547/2500000000000:ℚ),(12250680643/625000000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(397932592017/400000000000:ℚ),(18501904831/625000000000:ℚ),(12155176421/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960689719963/10000000000000:ℚ),(12250680643/625000000000:ℚ),(305473521/15625000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9886346721097/10000000000000:ℚ),(7406336053/125000000000:ℚ),(305473521/15625000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(13368078399/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 231 25 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3310545600000968341539827140541756056444444717319503104494201071879725480878949817317615898658294168813618720959525046590665698030772994464652202476455929401228681557576708882001262420042981770137844178668167449959503460747261913610446072178507905 (-1846911126081400700283/484375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311704401931064107784422727774978016281515918940736959552974464441531782900049068146961379671415700608682929363057653482037081145862883324700886886321420868013976730797033391336917965869845557857516505196587849172660010687218031962745010133704833 (-29560921513190303110137/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313374921875019962952288474143777911779066496892151611627016179119534358959229681408160386750399945459873243254288498331624888116316797265599866589253821122781731652963137124445005720549771973671051357988275810302871555378611959209726278410457217 (-236606662484150301393/62000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314229339365026690826561824483974056422686921387748434319241489445436610641155842098877953792040107119220435874272094556614811306389360743738651380211308159286892547492935382180087537465819907853595937142592542548802876860635388156414858608791812 (-14791729783797522924009/3875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314175838967975646394620292141678215226478347682877978045818898403143418171384184422996739445684310210071611620273120799519524265920261349875993431043980632416725386660461338347360505711193088741675365573569492601983264316939307603371784617283715 (-59165963544558626571807/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313490596297271908278512708333495359175060832783679962294606936925973102543733372393607767837522556158694583511446732987661775604466755354773666561695554455939044667783630859977085053809034782845837165227074283588884685715805787479524187662995720 (-59153731973205877092213/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313782295881778887119207428692567278458855939662101330497513766034854565925346969698431014281885576694799700904251603191597183364140760179515533180830811372832485839144977444523614719487759370654476987905552566866516657157413396824060296282349698 (-3697433675803813227627/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313795840286095545559720741606634559155140040105188938931090824888480015495596833901706495419447920604827189145540572163213144913295926087792077540336307749808743130652100194735086323398090314558269079961647620769930743898679470192174561062961283 (-29579590578730048737519/7750000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314072067993363577346781986501496191624402256993479089950204091902187982981756424298757617981751635803415064583684044559897997578792127870122813496023999937692402633233166551108932233728293764249558953621882277034847929769716481856152252031979789 (-29582056181067366271569/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314122208336266947557811028837851550276637099082390682871388176648498898169606443970055668664704603026510605796218479905476586137777595594473405601162000490262444205536687780010538741646491017504370789925260365695393924457894001199499449862525058 (-29582504011853907368937/7750000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314223348570809515483355351562861982430618841917898903494815354104081133388756373694679387182319289228591857715202907009443376579421389354000648052620659532918632671424370393088732639465315576498523020726866417237246704202795548672498648310370564 (-59166812311090801488291/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314030887794854234736538671625210078584689230068458812410843233635038385716625819237413382605649983957570052991210606380861299634017043617899232397597124716806770004495855854600582200224411691180852183150054372237650295812598175335711447415013507 (-29581688070802385785599/7750000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314220248985975377396666012908790774324790592920278388744963268034508860168394182731079629597953258451810884750921441308980395879481026306608326528546210937123317142877755168462569193237249499711689214384540804285962114411492623378904526747095307 (-14791689358899775838919/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308852445273645019018243331472395192477912522169215783036911661003591837552764161802667370600296335357661183070566064226001924190049097659179361531574568144070623307574887640666220606671054622776690772852221281524000433674597750052672626355622159 (-7383866441549113380057/1937500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313768178444971812108221551682643295039132478836760928520866023569794899055078934055767841075253954117435387395383173948665341925654072532175106250781717138861196965119306573966168647078406291240988797910725805396249180623792361261179385604599939 (-3697417879912518185931/968750000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313418263968833660219056545186123879434549805326414063415017586296182674519658416359540346803308840858361651848714786669932198477351482375085350210197864989753691061889307736470182465803396408082236924004773145366741710773133811134073496882663688 (-59152439862403844558637/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313798497073096446612067044448892269973535290457512974755667566680589379624131250630522468927543652974070503664664349490061454192391772457187560081996500135017300149306492722882502298766710390459157757142930027379501441527275762133908053761470593 (-184872585483721113207/48437500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313308033355240430384970108103974331364377259677313744333806584836378538208342184544125782499833732884711418186771013740071723182278956934598760701901571165533280446839658182140487035450592321980402666194152222660305923848982222056663474292412683 (-11830094237805652688523/3100000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314104366188272952173225767247698311443332555905131499087696420351325496289218702709712302230691115779883392122683759286057493221839818629275554668337126199603766308816899024659972480072935698285180590978636701973412803050438926466234006832586883 (-14791171893871293083673/3875000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313663652109349793772739903020071523749920554852619383454248399921042081438676263278457243872651218422726833678225139787249740184489998188453853689222211706847303557606337790262822875182877582400295676339993548728940100006213391709470555388793096 (-14789204879535858589011/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313521644239474974178716457848251307344285576846458616575288131621214283918992515693663280363707194652485747162048210320129176332422818831088975283769248855843305142857431728027233236040654472036990166420715009107966199974086632225574499562049802 (-59154284067166897288719/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309238382655879321557380848337075113421808254757622091726230865903498727372740205468657926032424855015865184979029200246777008862997230949050526494693031468056367065524817423317792516998139449146893800935286875668660536177376340432053832845381903 (-59077820398778155655259/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314097672126908462231619978806792266088292831895560957462825971432611872260496978002487837548543421033371386341254059012083588559937951989412476835589669094117765739010059690181032841219804023235628633629579339133580157489831405203608701663465739 (-7395571075542265202193/1937500000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314237309726028288740910869922303900093716506681290844027859672087625476849178862458305305266826992632287743234253171075835485708446762781182648191438710608450768795128384637057940221051189687926863534021328200672471986464721389230348931019854093 (-11833412493739019619357/3100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314236319942635901909794051806087805880001469878438120838693267745771890253875427561006770048782887773863983854484057224887567594792835075455404981482339175657042705658889191740648977709046364485136561478168790008742447976882872351667117867569282 (-59167044947284188000843/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309139873161405377231355093959687874216484231341127336144663692565867713125858081862394855915284100049529851284558433422795800234397818262573309435031781236982350418576485501470278054857859137723062795277337196089790461758260048091050759966159124 (-29538029767515500570277/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311051691877651273917649569904608517598648045704297121377213149796665647504423649173009633884817775657620031372767549324511718595882002917131924997365106573345970373621953705012364820231672483805267984081370403286455930377388947909444138304323714 (-59110190696227797186177/15500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314213580971543011970549728827299749166761004209722680799286256239668196194782605812351507529930346779498776339304981624247569211921837189909682798746323738717269893511669379578592024436031230120440824017432092968737124380040236097577575768666242 (-59166638373866968546023/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314095822794780772429685556724525042633743612426051256284312757796244599253378874982114652901790747243915299148708353675777555312907314019555390015501029155556436103178987213295757369666472806072942994184783002444431930564366214956761807177228418 (-59164536456697155820521/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313092521045015231067516266153288611828102662498509801969681992275535571005508923660908450533959159073309844952739651552197760464249756880915208289007290163321324235356249514656478068430075966485736505164191938380453672452368984701806283986735234 (-5914662480302092369317/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310343996752099692898655431800436221331136300341093258226278583309286763255596250571368505399187470292601544260545724232071992266394416396466516291026410933668994501266022128425165967203430716239663043401821192520759918593263565375113829282439298 (-59097556640473826826759/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311721514764979519123409370816851674751697990185472006724208888585853792034471412095178087217517748053180016605785764324897524485453030475975966552130244685649803496107706981689343173342475303320400355853928373395083844402652002959802193067196546 (-59122148166596431853043/15500000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313411700142126658104422869097379549594848175301554263914234606278633393270618972738457496432521820404435621532482884323252784907647468582591325967502288359472491299586746074800411971589069549226860461689822916481749887656048342318654916598976772 (-59152322692152202115451/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312999194889886177229803087046135050958527878750153528581550171352270812655715810098553836012092393704640511947952044890363640142651461657592138246335696930214578532390729441622336007389692832007931072012346109844904121899274566842510886312628493 (-59144957962453419930267/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314163857379541499177811409404420069342146074450294239728620076262776082274280321725014721764638611971998139886882639308709006586920240061565067226634491338501050274185941445216511865071142642596495635002763539999147661288761456341735800966762756 (-29582875421272093566237/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314104939220763046433803781055603226389238279987045060728420533939669187437376211590263008884132296936131128522488912145616249441759848607953085747257600448213114380547576406761754350653953537009187852921672225964785576504313496868511405765579021 (-11832939457538578508643/3100000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤231) (j : Fin n) :
    Fin 231 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough231 : ∀ j : Fin 39,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h231 : j.val<231
  · let offset : Fin 39 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough231 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 231 25 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3310545600000968341539827140541756056444444717319503104494201071879725480878949817317615898658294168813618720959525046590665698030772994464652202476455929401228681557576708882001262420042981770137844178668167449959503460747261913610446072178507905 (-1846911126081400700283/484375000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311704401931064107784422727774978016281515918940736959552974464441531782900049068146961379671415700608682929363057653482037081145862883324700886886321420868013976730797033391336917965869845557857516505196587849172660010687218031962745010133704833 (-29560921513190303110137/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313374921875019962952288474143777911779066496892151611627016179119534358959229681408160386750399945459873243254288498331624888116316797265599866589253821122781731652963137124445005720549771973671051357988275810302871555378611959209726278410457217 (-236606662484150301393/62000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 231 25 4 :=
  .leaf (decodeClippedLeaf 16 3314229339365026690826561824483974056422686921387748434319241489445436610641155842098877953792040107119220435874272094556614811306389360743738651380211308159286892547492935382180087537465819907853595937142592542548802876860635388156414858608791812 (-14791729783797522924009/3875000000000000000000:ℚ) true)

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 231 25 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314175838967975646394620292141678215226478347682877978045818898403143418171384184422996739445684310210071611620273120799519524265920261349875993431043980632416725386660461338347360505711193088741675365573569492601983264316939307603371784617283715 (-59165963544558626571807/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313490596297271908278512708333495359175060832783679962294606936925973102543733372393607767837522556158694583511446732987661775604466755354773666561695554455939044667783630859977085053809034782845837165227074283588884685715805787479524187662995720 (-59153731973205877092213/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313782295881778887119207428692567278458855939662101330497513766034854565925346969698431014281885576694799700904251603191597183364140760179515533180830811372832485839144977444523614719487759370654476987905552566866516657157413396824060296282349698 (-3697433675803813227627/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313795840286095545559720741606634559155140040105188938931090824888480015495596833901706495419447920604827189145540572163213144913295926087792077540336307749808743130652100194735086323398090314558269079961647620769930743898679470192174561062961283 (-29579590578730048737519/7750000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 231 25 4 :=
  .split 1 false packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 231 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3314072067993363577346781986501496191624402256993479089950204091902187982981756424298757617981751635803415064583684044559897997578792127870122813496023999937692402633233166551108932233728293764249558953621882277034847929769716481856152252031979789 (-29582056181067366271569/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314122208336266947557811028837851550276637099082390682871388176648498898169606443970055668664704603026510605796218479905476586137777595594473405601162000490262444205536687780010538741646491017504370789925260365695393924457894001199499449862525058 (-29582504011853907368937/7750000000000000000000:ℚ) true))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 231 25 4 :=
  .split 0 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 231 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3314223348570809515483355351562861982430618841917898903494815354104081133388756373694679387182319289228591857715202907009443376579421389354000648052620659532918632671424370393088732639465315576498523020726866417237246704202795548672498648310370564 (-59166812311090801488291/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314030887794854234736538671625210078584689230068458812410843233635038385716625819237413382605649983957570052991210606380861299634017043617899232397597124716806770004495855854600582200224411691180852183150054372237650295812598175335711447415013507 (-29581688070802385785599/7750000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314220248985975377396666012908790774324790592920278388744963268034508860168394182731079629597953258451810884750921441308980395879481026306608326528546210937123317142877755168462569193237249499711689214384540804285962114411492623378904526747095307 (-14791689358899775838919/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308852445273645019018243331472395192477912522169215783036911661003591837552764161802667370600296335357661183070566064226001924190049097659179361531574568144070623307574887640666220606671054622776690772852221281524000433674597750052672626355622159 (-7383866441549113380057/1937500000000000000000:ℚ) true))))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 231 25 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3313768178444971812108221551682643295039132478836760928520866023569794899055078934055767841075253954117435387395383173948665341925654072532175106250781717138861196965119306573966168647078406291240988797910725805396249180623792361261179385604599939 (-3697417879912518185931/968750000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313418263968833660219056545186123879434549805326414063415017586296182674519658416359540346803308840858361651848714786669932198477351482375085350210197864989753691061889307736470182465803396408082236924004773145366741710773133811134073496882663688 (-59152439862403844558637/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313798497073096446612067044448892269973535290457512974755667566680589379624131250630522468927543652974070503664664349490061454192391772457187560081996500135017300149306492722882502298766710390459157757142930027379501441527275762133908053761470593 (-184872585483721113207/48437500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313308033355240430384970108103974331364377259677313744333806584836378538208342184544125782499833732884711418186771013740071723182278956934598760701901571165533280446839658182140487035450592321980402666194152222660305923848982222056663474292412683 (-11830094237805652688523/3100000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 231 25 4 :=
  .leaf (decodeClippedLeaf 16 3314104366188272952173225767247698311443332555905131499087696420351325496289218702709712302230691115779883392122683759286057493221839818629275554668337126199603766308816899024659972480072935698285180590978636701973412803050438926466234006832586883 (-14791171893871293083673/3875000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 231 25 4 :=
  .split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313663652109349793772739903020071523749920554852619383454248399921042081438676263278457243872651218422726833678225139787249740184489998188453853689222211706847303557606337790262822875182877582400295676339993548728940100006213391709470555388793096 (-14789204879535858589011/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313521644239474974178716457848251307344285576846458616575288131621214283918992515693663280363707194652485747162048210320129176332422818831088975283769248855843305142857431728027233236040654472036990166420715009107966199974086632225574499562049802 (-59154284067166897288719/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309238382655879321557380848337075113421808254757622091726230865903498727372740205468657926032424855015865184979029200246777008862997230949050526494693031468056367065524817423317792516998139449146893800935286875668660536177376340432053832845381903 (-59077820398778155655259/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314097672126908462231619978806792266088292831895560957462825971432611872260496978002487837548543421033371386341254059012083588559937951989412476835589669094117765739010059690181032841219804023235628633629579339133580157489831405203608701663465739 (-7395571075542265202193/1937500000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 231 25 4 :=
  .split 0 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 231 25 4 :=
  .split 2 true packedTree7_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 231 25 4 :=
  .split 1 false packedTree6_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet0 : ClippedChartTree 231 25 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3314237309726028288740910869922303900093716506681290844027859672087625476849178862458305305266826992632287743234253171075835485708446762781182648191438710608450768795128384637057940221051189687926863534021328200672471986464721389230348931019854093 (-11833412493739019619357/3100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314236319942635901909794051806087805880001469878438120838693267745771890253875427561006770048782887773863983854484057224887567594792835075455404981482339175657042705658889191740648977709046364485136561478168790008742447976882872351667117867569282 (-59167044947284188000843/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309139873161405377231355093959687874216484231341127336144663692565867713125858081862394855915284100049529851284558433422795800234397818262573309435031781236982350418576485501470278054857859137723062795277337196089790461758260048091050759966159124 (-29538029767515500570277/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311051691877651273917649569904608517598648045704297121377213149796665647504423649173009633884817775657620031372767549324511718595882002917131924997365106573345970373621953705012364820231672483805267984081370403286455930377388947909444138304323714 (-59110190696227797186177/15500000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 231 25 4 :=
  .leaf (decodeClippedLeaf 16 3314213580971543011970549728827299749166761004209722680799286256239668196194782605812351507529930346779498776339304981624247569211921837189909682798746323738717269893511669379578592024436031230120440824017432092968737124380040236097577575768666242 (-59166638373866968546023/15500000000000000000000:ℚ) true)

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 231 25 4 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314095822794780772429685556724525042633743612426051256284312757796244599253378874982114652901790747243915299148708353675777555312907314019555390015501029155556436103178987213295757369666472806072942994184783002444431930564366214956761807177228418 (-59164536456697155820521/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313092521045015231067516266153288611828102662498509801969681992275535571005508923660908450533959159073309844952739651552197760464249756880915208289007290163321324235356249514656478068430075966485736505164191938380453672452368984701806283986735234 (-5914662480302092369317/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310343996752099692898655431800436221331136300341093258226278583309286763255596250571368505399187470292601544260545724232071992266394416396466516291026410933668994501266022128425165967203430716239663043401821192520759918593263565375113829282439298 (-59097556640473826826759/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311721514764979519123409370816851674751697990185472006724208888585853792034471412095178087217517748053180016605785764324897524485453030475975966552130244685649803496107706981689343173342475303320400355853928373395083844402652002959802193067196546 (-59122148166596431853043/15500000000000000000000:ℚ) true))

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 231 25 4 :=
  .split 2 true packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 231 25 4 :=
  .split 1 false packedTree13_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 231 25 4 :=
  .split 0 true packedTree12_packet1 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 231 25 4 :=
  .split 2 false packedTree5_packet1 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 231 25 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313411700142126658104422869097379549594848175301554263914234606278633393270618972738457496432521820404435621532482884323252784907647468582591325967502288359472491299586746074800411971589069549226860461689822916481749887656048342318654916598976772 (-59152322692152202115451/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312999194889886177229803087046135050958527878750153528581550171352270812655715810098553836012092393704640511947952044890363640142651461657592138246335696930214578532390729441622336007389692832007931072012346109844904121899274566842510886312628493 (-59144957962453419930267/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314163857379541499177811409404420069342146074450294239728620076262776082274280321725014721764638611971998139886882639308709006586920240061565067226634491338501050274185941445216511865071142642596495635002763539999147661288761456341735800966762756 (-29582875421272093566237/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314104939220763046433803781055603226389238279987045060728420533939669187437376211590263008884132296936131128522488912145616249441759848607953085747257600448213114380547576406761754350653953537009187852921672225964785576504313496868511405765579021 (-11832939457538578508643/3100000000000000000000:ℚ) true)))

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 231 25 4 :=
  .split 1 true packedTree19_packet0 packedTree20_packet0

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree20OK_packet0⟩

private def packedTree22_packet0 : ClippedChartTree 231 25 4 :=
  .split 0 false packedTree0_packet1 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree21OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Positive0BoxG9S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Positive0BoxG9S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG9S1Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet2 : Array ℕ := #[956423307816160574334953696635128080263234499546173553706760785533264214753821397063525353688388129548337650255237156285998663664376055074935631695108474459486348395954598659783968779180803127598238007974110648272633793000112402474842177342018365134486055116289856310962738633975762723291840677984802240469749244135524309384470419957816773898731812716096287096859566561511059388678508659247798853320577863450408312,
  970143858667276001380926428214760380533687800239386492055540752925238131809100425492746463386651193884946162746225870291681119919191806834784822931139999827205908101058974486203902881039548129593313122970740980793918482407476651498697919680411576969152136426613726121105721214750514222914795495629072419397467757059687198650504996984671311924607159213860797540941945644169506849375543678032640311930109543414094211,
  972893006413561660392998854203585911635171161115384852602233012579335418490471426565954500157351632798927516102713153096724922098562600382200070443000623782619533350944334595231373153808011168374254137398949112727580572536691197315394147694641580262748145942967052437183288283504160146867446876206103771333849138172874051310681470854391806426554138828948876222791349872181037409977684991757173174129836688456226839,
  975712020972259008542304177144100510238747056263692108435231002475015105120089819523701229728470292315310403287994525427362941984484177665254538184331007469606818236892887540953922818287086480005429650225747344081100174371776848188251485234707164999867071932917384165800767736866339809040485692045123371968819546778017026211666829019073695583352220594355016516129550923242312874621272319646621238578678521449488285,
  979334078439558855469740420387881962081473782778895730231617717753247718844692537051398116724457592681991823964096173576403804129257757156072263120845967849954860587095785625249532882154194795712762379190516201526818135346465764917767464872141274617601392234167202629208966189222576021343650229183697172739698877159106570936227432971653064429630423042504833421488257736924748275275405650100851334115281632710795733,
  984577180653535872744216816491504217831569534214331059383981151527519661163034552586710810922468424400069387683594091006707384827174531718495281582266889774800589623844858818689499751284295861515116796857721406238461335849709870598907772903238227778424170814983611624354906482553214248783585003969518000625224515087194607458192069777838546382036654929663189889485861792818634125268696027831702492076276167997717256,
  430078292456953079741641970350619048218420769831314151647411053641507560953314856274252607284408434492846029438789950756634645363773332992079543632010890871906060144919405262203247751512007213609002838723904577866306376158101452052202643594743605748589070318125155408308293722964388627885893542951838189542253090670695728890689961844428175830049137955724967781815234957576624041842831264088290928760640385592990982,
  965867782540869372100422247463757563467839952976076106064000335688053054383366578153285895616274966587501690294674489930806865178174071305886601307862735278519382014428035484015956033948256188888999243845642808076411949700420030822369937198773305561240369966145363767186676960415794997998733987310289001698218869159356682032278663361122920983586622332789488312010597578992727314823302197999527603076379714872533160,
  414230202543738748413892342171012952430583392005975853742307175286277444093440252304977874341305721800140584106226948033279593040356219676579323931531767527681771589519587822994613851092930711342772700489272768764407361111890492170012894450194524409974349015442070062145929306476400738986398088124541726208419607685655407258497281470011479633268772180174813190737594914123386997831158093787306326062838665307158763,
  964448766367689410297315593784020397224812252484381511030613254072987253639743055004935598881285429276025695767313402738631029169269617584289513721165979805662803207594213038570363325222566396175773733945881327752193805386782611604972072191146115570703309030757680557906293092632110675490720046842989194028649032803216013819858995813835103224880458245597389038453775919448629132895617291993218184404078336930702703,
  415657465269394753232287984132657197266392666324689347082593098051617988456801078375623416033689893253202422643546108510932029019598104505500536082110969873016212421722696016346127320851800194064239320432829717863572735852434458959229690455119325728142415164036416609472203318718906232303571865560020443626049163285954667930919337249649180896860793793978481880624730837512474418107567520401623413487624879794261586,
  880744107997566828711959580699443704981729610146067487757575204577402925617123604709336819099688975462344624636379579918865965133677986015668887721675696182372407212090803697110526302721592367342042802519970435407993377319058538406810315342774304213679045891124375352244745342018575500115132631641397651926518389269667183163420835219923775737586310912967307054575953112103637561860816442788475451076653254265632323,
  972345855545845488872911698920899957310972300931355976189677567478945332401835138152114112000220010434634047962584318677228411178660770038815905773024631814919401596818782770273153931591252786406900211192577563200854620607183701354381271889071186884580636172958983167988330526612907125751887778392819393584003674283082004881385587925150887344106958037098407587708283050078517071556297937826732724572391330029581869,
  978459901423901724990924018476331695094863457544675817462034361599106827649136964643171649695245622194396357427515148471737550535427923042437319075404536386783768569809680502362224580664650123684832602873053729022780078426329872938620762699760066501317592065943715722599607874516256765556945722035105120973143558068104522891571604737062279750936746841639731654300274610623945725959508887037295201050186694199751245,
  969746583200241442484191093384621494868385303615723248044655604277030561245612902456007205252459860102315057580928319822760832750304881052878280447872558574226100380627384240692504633241333083750661680431255439368348018533630978059248463836262890718498134427619924797937388388424578050430960310799397126940888920435421211068224810841766773018469544187871464630494316073449286274392259714188208991728404886873204384,
  876295897626054906477102061807614479308507739151181461022423848239172245899277620828981776522222641952361118925937771045426577671735849157040697765628671642369603933997524714876626001573499849518361611300208609095472118527666560288963954976435498603535797369592099365536336738635877697013439297503391493578643298653449970196487664106447408393574709687735732808741293330299387735361075971236144485025551930390345294,
  867677678600265884926083622162485143151231602981734633251327683607118773607821781810452107735037449593936146044576908707307947371714293671047795847669189947568997223303341632479069356313390963115826622560827873905099379920430744144314711635093783835057666169038516737266365006641739256790362749577350413936917591933128453227070781925640561683517708655277970784330484805927688109830209845815874305482958630585683382,
  971830896349734349481829963865405756432241762610895111290171691183864671605217908758543713892372627190025908673132825944534591385055000001960509970119168350456328398418611338975887773401298170349097810693593114730730805158344561666584428564670277018957247898509038161276214763141012355622592860233258205407080165347669944085531579659647918642618355753053540151120147809715055588068125599638346211030213285473501653,
  853788943922126147905815421381622722205127993264154487904617737636077130250422012494755541337303002613810957115105983814438990219629636813662600969751557445093211412938017078021495845536637345257159831597435526511907740095605177506351202062713075546569033668027268536878017482389471768797880369914858709372555359084101564688497393147462510656287741161780350182552520804971903652308734038149717801512213461696054130,
  955674557324769952139292572374300817467894770287837958726719646598790427300434261675990676660639977662635507048536467202901971235460840373271017816446556767606429755914563681311479484133239975861926416735007576779883695555723424660590161874683063100232127295134316823280226002878012509572175449664234027832963241072313663505154093673262188619230584742555763401786640724325233638414376519845822359038487096932892514,
  882924392812446873873428528829480275365417895669400375275017777529557724839632664517348099259381917097464753395622980075549396379625664895594026884323811800604650127597324565147063580664220295203708926939446796116139906041147938448261883593873544045857756075769973987031005431749159119986600755538561111781672841502456534108140355789411917908592776494492960341221655284062961313385260125884323159709753299121610332,
  981071422885558266651642558888487489412211863760592626861278240495063890562699020948252864799632889780254902665622080309337224697360504615987746475250622771816777466636005319072021022986935988422183865400373293615039289138378367447310761146589922815369059162904624153444394725904475074866970227006478516727423671947923082128362794838619956492546349752315491695196083422957916788701552911078358032227805904683778040,
  879355636933815596812660395321365282027274442835920302754827399322997166633263777149600456176890432841120775564844257104900008199475773951405040312803500981635423236346666271408113210170816014636226379576540089302685900279938608608120485413174672308895939058741352652398363512802346901510850802301525711805603858273838381873500080793869414165987553187608707134213683075219805079690652238688775795061256281629986586,
  971304351677265651560166962135815132359325303809786037548385706512247504460595253682080245049298171115098294810090421424564871804640096129668711573763078949390825203373943591104965055981291744403845385368084376895867264236646773899625697058666078495590330818194617679163123732933292557757107855334891680036894075806859172448303702773985925200359547764915300943782368659964100594083153142211848462106480502675686158,
  879891870332579143307258626390204640362268541322073693451475507477431910904239805075887089373583333758171012627220702080558512493126104430252774727822265409970600085431582416475412543447262960872067293641499406158268394193157795953682377900838071190545698584692007102689984174628107469820067533504260540245909260134093048738926550414703694927512879307988506990514784629048267182446307380468587161148620957477122119,
  963976346496461897148888266626073619319551371670005626993678601439610617531080036149708701400016123320103009490622226585218131665699878756737173436267452686240803289691900558213207801807512693638796185545880394236112296200174778945029009470871067818738131818972138877463800553292842460523779135657405847452914331008141990591964200463602138222702485186534218508589706113464204576167527604489310291841886375944859620,
  438228559842306164814032957136285114973708625251278157491366413138572313800326724372444946355377611215958042870295451147639084875247388290728121518109625828964842887084783105792118262844970130132553980958785990777137327091019420640922829677694701029199406944981634748800579804775500610120427685665831275746412056080921618033931756987943061377748809542201861480820328486891105460917702736051171209086860736549228755,
  885170735318057079554907200648410732945621945552163070568021249450509005508323768734320317336085486343953852645371519100041163612213591806152528755819856558587641970847840442509203214374132583192207818775610235995787750708491177585314058332694607526920561556189949691512063310060995734787413372947812945630851852011383283646144322445827626112073160725440805643338596888770853232732890574930529692570081371070037546,
  947568597033721473474375924099762621086235513711079018484936902849681446033237933048671589146975698909116490683816850443928631724394978491985059680312169101857482098933829081322325606196895294412595108292145327838999697661424830809447203730415074791812298481536170019984655020140580785897689969126078829451128320962800321047220452338524057764391139883123554205493105959287371012175361632560847369785338732576064719,
  439022487067426935206408722387004712125955362743202986155070893472848139047502941120237649811658620406233550497214738032486942792564135477044745790746768896653518475666211368096457980087366258102450873231602065747898342887815598577377438885704638762070536485189982586386659968052158529713270996566672390847981095030027183316377650287787510978939124571292007649736894777783122884121474819001835453999163939392868424,
  894110377391008054029170237697072351531306100321962026088627063804849068089205437128325295215166196273225820095524298588111723019262946381598570155956565848018509626548926017260507854345316956563405672843322817541194357790234208298345865559599506476914556372060285028822188280079308575295228836761037656249172724131747343422914533968874603879352986661423396838417557395414505126378430983384648933663303819461784021,
  432870225326287043759682910441779983933908443285823421908934574970596736469599110742255913927924763747563913068715546250063178507822042002483366713876041279078994891615464715827041577134037268985053203097614526316718024346364891571265147765980961041839689509091347628435673582393524408432612236146270226513210625542129856555333088710816592247932529394453332504803059545922225220549757235808432355681227357897941425,
  968849233618084590230134051739140196163136893323682945534825212993122271618499980680495377756934163693647183780708410470014561104551026215597621751812610810504703884183324821077146258781127773446585946073036131032477391982594063883916662832924760390064400892860755189649845445960485375519103435693122314281973198624586165654113835794570319667698765839795494013556151442815596839041277810388549501548401900803237899,
  41861368559085639180786763]

private def model_packet2 : ClippedChartReplay 64 529 39 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9968964230453/10000000000000:ℚ),(35576396509/1250000000000:ℚ),(63366479/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124720501633/125000000000:ℚ),(2925764263/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4970579787757/5000000000000:ℚ),(11931621047/312500000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9965541316103/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(1995477289/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2925764263/156250000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9925896279009/10000000000000:ℚ),(23842785259/625000000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9890106448149/10000000000000:ℚ),(2972924841/78125000000:ℚ),(23663075069/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(1990058901697/2000000000000:ℚ),(35545842311/1250000000000:ℚ),(11614358387/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2972924841/78125000000:ℚ),(-203298379/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9965449653509/10000000000000:ℚ),(35576396509/1250000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(996231546363/1000000000000:ℚ),(2925764263/156250000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4991271761397/5000000000000:ℚ),(2310315903/156250000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4986077100427/5000000000000:ℚ),(2308322067/156250000000:ℚ),(922414509/62500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4973778678897/5000000000000:ℚ),(4768006373/156250000000:ℚ),(922414509/62500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(311569713259/312500000000:ℚ),(3543206459/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(501622293477/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9890106448149/10000000000000:ℚ),(35772728879/625000000000:ℚ),(5836872459/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1000906906757/1000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(28875737289/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(28875737289/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(25640353671/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3354225730890117361588313165632657022369172578225111712747338397757357166831437083826387625122452504809106154382763461453779683572507810625287406787545507030114858789819522704848807088150558516060552759409504048347623241884571682899357164722782337 (-10479166290981295840257/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355517346123310787895906922442498988093479257950438962703950403758794450163910027026262960625934393079101153321115612481889784353131888330481589357614024193090203850364872558961520592331332947171102229696547900463464615574346113118789871337074817 (-26208003779629835159763/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355653232964311983729343449401468575697188433815168715823921607429712506590816219711995692074740432374362912943003396784233011149696810158545163933369048463460095520474535959208806532691695650999003494792324106175874300653387893140182798565048449 (-104836260119382171293853/27125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356922187367207128606503085249085694601148676068284421037082818061454444073479548563539193554151405129452163293262435822375900392253066277662535808406464296791710381503843603514779904292832764322430297036024906083595504688684477146324920169009283 (-10487590380221205588249/2712500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357549058864691594938170709604902181802392285469463770960358494688062524956127927424224558979543119940683257450684496923732959722945159547073332370972793650110166511293733917957293355188388366299290331197181132219453975939767670778767596163776774 (-104895489044182627770009/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357484228052490803838296082003541707760706348439566127382595092426662081933091070687860498648837606449376145578504961309204075424302192174539729550000228038785908469648823071841621348822764939395217757291037949999508106470209159623606860813517063 (-104893464239956358877549/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357875348774069597930689958821872547384768732463835711096485955577562291763003810842901646437678322469068902598472915740860812658466629682098318609947152858630476749235329995555273951316200829107134832808893219646033953044873437252789135821721731 (-13113210599680249694337/3390625000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357889466210876313343857194469131807481473325501382952668164622639476088388326265180261471200857297347334400261584114480350231950046781823184930880136452477823534298009415731760958704573570516821690467788378841100238441633297218455563002423099654 (-26226531441270977359281/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357630976463876641666419846942392597899555878656009454136795179824958801548115470970803505006490277723561420744318753254888529011396255805962526422157195107292168761297252042978933993797189440607615060201805166304276534761395300549670988098650375 (-104898047249432408898663/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357800151283179579224612974053936488427993067104572976955450462375515846999389281115852691042370865440016345212208713072234196544514784018231745363110234347045693681370553972595002421148876147058625121916456383652963757283626782070061326227816711 (-26225834204319747187467/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357894597456358108655835702489914483934632067800853874889119649010859979931390471273511579691551491265646457564381718888111841664235087356800651440359728374927909207637091286260263547432416125511265832515647078333924271597595566395366589816193292 (-104906284877147283907449/27125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357219148431852151031337667236037040637009614083494617345372085158684258058057134554488764404082626646674103950137897504045386648704638141509360904340041741671115535961257277065354360556505184902818804879164441683369192699747076649183421870907522 (-819415484332068202839/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357321460778307375104809764038371145545937996113474586327168576662121158622723065788363035835428276673262101059890911719355136503142119712814823514244269908884282024212868647708062129360757549680854880905119273686097195256562653125233513364848769 (-839107052286789407133/217000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354721872839013688550367438350750430055362761010538322067307674937788822612596543116893317752181991627893578650110941365237077972736140665503612368840936773870973778508087628984207223995184746485105999261948425052691173891844628397471071651590274 (-26201791187203826711787/6781250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357698255687627135840491412891822512236788255853641401724565420523389105512730511846285823053952837541733131154798264667945448637840243104826619604071449521041325270791785527514501838853271362309051633820667858538068089426968143304085872992944258 (-1311251874645455563467/339062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357525434297931355460045977853257762594820127515473221200345577402637703202267431435650815678976397316465735611025336265617407841361309724934970032371139338501648208353732933360382646271579369504508020245311107666596597671120872901287119637065858 (-104894753932698619346529/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357788247835539613969697484570252905407348128068318696814843694072308896234975388355655705825059187114931223199158148272233791783522669527073328220371240258785611444849133972351704176625913828309800689018502968062002501080883058348910889049366658 (-5245148105716667292261/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355271775654274736561353979015851904525359218039940043946609719758190816158038493644406668418938911690932796187591439586065036174607742598263698873093429813331350339867603333315559636756382962105931001684371589645266545523928483555624716786339970 (-26206085634453847654977/6781250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357106339172052813399081105528827266808083381591086607824273659819868082046197891927891301164363784041265811634455328875631480651302866185693240027576179735928343666727792120878008063206824550924764065578532676043585192714327928239774193132089475 (-52440830122571582979897/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357536035399002521646210998278567000972988141260503002505376019372673489870707193146680738171413115691013147494714634294392300253549007822397433591276253335149873359521064547818035576122102283477142076897839858148874683904770463746254019976577286 (-52447541679748603544283/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357492250507355588210051764201279885888078023134588194119967206891392158927060623885561300302175878296479608442231491133386647976371102501857786713610831779324343401651272429554243053739981176705844897195770740650933230465600798374996061909762311 (-104893713348346933669311/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357537858684199350748349640332931206017764420095466539836058235503064112291401557811950076215449528339128715808205225549163435329729569179214640433113864253561938397263648444185541258743551049663788243610625883630695821534266778863155311086899331 (-2622378475734940288827/678125000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357064247330945254805724201700552835180618536035952678180063831736699355574439006821288648419723599458297897373145670247464891195456543144337570959845189292131681340106076634647199167351893001725150832189224034575009591127977975357550990645870859 (-2622008559868994298141/678125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357513608991085820742639929423891616896871382567441678000817494272205201491818133869804108760965751433063114665853180016710856927023603358580068223093434528619939020400454592269375022312297020099526823362956220594991929188461605588201607084196102 (-26223595445747307004989/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357886184297523266325970579051963520896556339566851205837767587323074561439445075585126964658625285327774781702284820034541017972716376210504877875948851145522328019460576960212124896250822453215945582178948119578204381947712542498006606467645702 (-26226505543233599209029/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356827584912440491513649790529843476093888589553877451724952653707068182893829905857645631696142966311619070326523744569937783830607250324282600263318381554429197962984019673587035745447169182537915843989924178893352144418868734099080355718185222 (-209745904586397999959703/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357875166445549513027255982197672984046298368724391344108745379046487540725447091927984854126075606457564777952262872913059294982919170372879264837423966350330701824823807368127888171440584819960456909745266247366771947247675771974123127245717767 (-13113209722040468198937/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353038016866191400846970601954412682848164841419726717942406086013602027961491353342184720830483057329526438681987299393342052557621570496242961759572072338765459429667591874893412947829798754322495902029309571962102493772506747862099699320570138 (-13094319886769424399903/3390625000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357900458015918249831880687849152355434067476665803697907970707702995448602305538332567849324517021646373202384652855069124437507030694105082614660706020894373102492765425566170252067798949602125164646984208559009095036407039226798312176634441859 (-104906468986711955089221/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357885923828208882734875190665945396181836921832052087485736376985491066585974161092333258147054587091294794796834467253029659548848808278618493264290780552401707417303594204357173412512547063573964465890068205679555327611183549257034562741289222 (-1639156450624751020419/423828125000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357486754604834342772825178062031700294397847613464555825254828367519941847598651087929548987696869529826242704208153456603151422926340335421831042100526318928200923508099532629162444389238799988318601013969190427656431317046588135753061629034624 (-104893543409254989677913/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357775901590066617852299403221240572158123460389066036826970910153267952636402799563386768641061798796836448234284143803285686976923634821524066739535938381857589810066944102804650107110676424707186969902804376750558025832647663730302699490853127 (-104902575433543935172113/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357727975236330640373416344726822217792900199675016013517708213844364450874244321822144169405674820315133107291029809717089869854411282204516470743643904659451620112422615455429121446177980508345658345470748414180849854176556990860788521182249228 (-104901078664570426535817/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357848624622475184035562749355430105436012952965176649875150086142709191262101931200340397422018474604338765966584559507440145002933890202651250780037100258096242583796162112198331274522247369204125814093510674378612225755909275104918914275291267 (-20980969752517241105463/5425000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357810752384251015147219895299147907406937231963952101493172519851616689039622031612291425061205997000686139399116237034515807454462463176601678981087828204562296541509893192360883587508214763673030122344191600069331946185469812598709691864486017 (-10490366598242448460833/2712500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357888528521347093455322740694121933858240633436263968029137405022226447465555210180910413658705750815924182003108886806584135662552112297722090224202249822716797385266117435548685972353704996926142795569906030912173130393026078223055795003932934 (-262265240680086825267/67812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357601986229253090003796226425087622186741908997400173761129677274155418170668510685601620398419765653771098734757592095742754513780686078859514203248061027159093697119352785179645431449255914186173997019261051473377005761031079212341960506069123 (-13112142807023390551353/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357767592618956849576398504366432619779126855776843048292237155455267353532944196142633702995771591363293245818491262447323678369669760263988397915298346704046951132959102648031684848551625529310002896133418655780051295002991537401450923330715910 (-26225579478962236689201/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356844645652493425971795160106860171946043052025395671146678747626836550625954957057449076475801590792615692234777824428907570158025264772842131028816535308222164887519231475249047075590205209782994443419964128446454978881650978070034911548752139 (-13109185414824166130997/3390625000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357505716770877965120491536955857241393333840463756857785934637801827587035182364251661169225427956194543327495086270777307382604951027328454207664546825023317693080562031584767350415485534640004592446553078627762752979029522353830085464284283143 (-26223534434317652667771/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357863940218125634628344289549418728975734041933947241568661400494748257863332811765391724793903428832497217625226094290887025624630871176933748346881097947440882275619632839314763307180175451194076966436043943833877914928868173361929313466007815 (-1639145731053097763799/423828125000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356077277007152918951767465690208005558577513492343924078021041486064000685762313498374528170988765596271804138786496579410311737693414017129894524557471782872994831298408798848156398829294528488967175111558961584172912978243555214429665625161859 (-20969902120813015435407/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357738003304910677177370223730368357462101451038190981900274687577857991723884021170010361986336756573992554591296953757511272673454980611888871041599505543718884815233019218311932873596896278175101937660066750991785348375508751758006584074387724 (-10490139191996779855473/2712500000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357233344009453767280821968731873614859273445937575741649884715948079367642192016700939685295447469372066955882511666828964116587047278096181822977756451565667618348293848976628525246572403077984296739609550986376888085735391465481337734954274946 (-104885625718548368390601/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357162314027584826636723274149595392874314395829779207638790078232966111284141127226202083776285748315834177044149492676580571917611653885974057172104112409149899420225215749505083868955915819555775547258759720867580480784521315774807400219283586 (-2622085150480602632223/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354739871268596355013352070409275773929666741711132127008716743651142803692865452500808637552406883966338274966555615210685728737773810431022553939618883620546227997826270747436120403458161767764054802410207035663661378070067691506036987689971842 (-52403863065294241198629/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357786867348177260843450977301661542913739233565364016971920937689928889029469190147950427183318563949708299039579108244020092896713405713908297864584124166356998752005758367962971804943378919956385985703627723554442695255226504132860366087061634 (-104902920610830373161237/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357674005994513802173213638996055103062278309050596627572864768114460124708434299886276253945541581707094830827062406827013548867438993253992127862885361601960403528330414082338657360637050116289561719348418758075269218161949473059383297589461122 (-6556212130372632752487/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356069645256259119192761269657785696796533788011334628911179297015439545471510639556821808255918052791468420238079972489730568487224743470397592514101504012168872049851744233034036282580829388092603470523452778594341804177667416385927572878880898 (-4193970799965406163211/1085000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355940192007308864360003503263708841342542950365192129875896860315037973940476445053414673700057649934375253567887448948617641438604233042502734556074994914159472159725008173908064604750676026726801854636602953130641022676267924947580331123589250 (-20969045590459362419421/5425000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357451252637365689371276240804652630997372829175776998330558470035012188738172350856677863238687916741333969674473679259325223769593725341849470046324713496192572898529711326301592556465010994056792070105177357288237402266917146254304166579204226 (-52446217897132460816703/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357675594857327875564525683370503167427869634420865131615544542205197091164962642757228622990204794814743361767083902010708319030111450771175087821474789572538841978064393574762086417101823055043270887734958183517700690032277383880586879559078018 (-26224860698133024906801/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357103135399492799299023415418295495247187849933544593729129277845416345914995222441686702413770796931192425184691009775188757489783770425995190239019734100181730711570185736683660302435080751882470637302887267430955363328061587621809282887491714 (-3277548692926565756787/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354741590366066742529021058814447312025593071621988605177017013200964240493644164175342751756733053555075612123838342059215522896605646771999168208244920794001719450291160871319642469447331473514030196749055235205458120704997672744854807910318210 (-20961556146840384600951/5425000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357902724098947912481079263778258712932027295616888643939819823608432040229027327670902633281664530186007042376644122284619622131863096741143393676576297953770480536249428733405548176957889968201864141050093578724360147096478456776690760968089730 (-2098130780809041373173/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357629595976513598915896835496122788841013096686899181528225322344807135262822447460845753681541344755867572038556487950503685866671915766154546400660834431461824913198702072886202889264836750427872310000292784514345048887371523025575392678219904 (-104898006897779283921903/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357522543088548778854705278841179556424682175355500892356205409126174765687823664305447853876468939133429492303220886301038720325785673362443963987023226561966375356177445405833979296023854335843833956180208198990863729905996839988340179569614978 (-104894659947409467124509/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356320216736120259264147058409966586392583090408951944821109911606900384618071286308885395465377513897661013347683638754068127389699329263533006640222588110234157859553420943073709842582557598002482412897329172271266490900948683542160089583612034 (-20971419549368332645089/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356520048793655408905752887041687399470102901987697310592069225352533292881647474398909456703970227552458476139050754754121661841295725823622621094554673138318783563149183490055340502329441609403236491453928941113868315366925082258781432377180290 (-1048633408296185632971/271250000000000000000:ℚ) true)))))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357898660777653354769361252923984814640818334793918787655572114806383826124670332441386827894916566186397652962463908072460470381738492960474419373588022932386190620551766274373526881028673722465047442917625336440546899496572611436421385361375515 (-104906413389296466664257/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357872197095372427807802913930261470769274966457667664702658539480890391999463764794247911551404361944983692834222319547965959351456669028522373856203512009546516134867955716878644380709741385933629047580353402580221308255462023886907073232228482 (-26226396480422187607989/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357842034748836504744953251500926914416575973450893310762679712970241341279641531419264436168461664528641854689428091960135004688967566597703380605437600932406893235791950091224482514358283271150166937657131894283148818748199226410504008799437068 (-13113080305384059624003/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357867013756028735760110647752088312748314106018588164775622797424711473510949950821305449423315134664306849220536328450971047195020279318178520661746893753464529321286463707616353846751673523411112251395186030260391658263574860983322665795535123 (-10490542359881407205889/2712500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357662467203913753302389703616405070246832065767698968237415028262514860500716976898287417869297761054514049958403325753463048478484990099579937664546896808878285805650367451574890471843264974761105648164179513117979127000033369652993132480250139 (-20979806807970853296117/5425000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357278066590630804236076557494245383048322642214357445086463634265131658569918854924118106803762336743019291964483000729457428185304370647893286793230303602685267503470690386723872165569220751514956423059828730456695156764779401528881368692760707 (-104887023046414652116761/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357842060795768194155469290829369773422145231289561691633030987431144422757435605783649977077543845575836181522447560058692091768381577168685391034846422836238825310816206673532090329830248234026282575663198337815239653544319396344009752750407948 (-104904646541267283370599/27125000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3355837749426197054757401303545518511843240093675230783948502757879537626377450605325919246353912868557418369598040662340818311642942559841019278064988746052632887027090010539487575367874408306616115741636552898438928261465825204437744252364468355 (-52421013843104428535301/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357862064839066382232910855603332658295145769791531347633323943652619933023312194357177747833842965055624300659278108610015969644580333379664681828936536776872298572006524049713723944267509035858074617083792807338765497041957709243722398374904076 (-10490527049244954143547/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355291675509848286406957540327908913472446539886256545408498868246122790348575238921945723290374998283475957347019521717027873232395488641483634411292415636745744635899230473578877061995865646014174903222217288558480022193254346358949827438547075 (-104824965386825223737367/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356954146952008059762690401245335984169992352422785985462521076584626093747273028816509814953637502814012107437446737401443542463023358063747808628883835576653625943126929663646822181396436270755074447251795179865859500331601292935770017080795267 (-104876904988397342972691/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357832918322853644795320188006733194220307149913944836447843480363407733165856711598673874662613261216408310474569437686487881716156673866446992363263147997982393040255437027647377375151009584944188424360904049648336792975334386254832815139275014 (-104904357857922136395429/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357585446427827118301224219588548211483433550855244581929048590002918725264522850280174873422963231638189675737444885544586432275546202417931873655489878563375239671434220649028301392368665994228401721757763312238232158440701923367979346592874759 (-13112078326815024983337/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355832644227647108498234227779387869091897657907759983434772086487306875858554604658383330803021966687566948180234436492743938516678142344764310566920775900122667714623931794781369508644703610432711636585154838281038428379516696755972967483392268 (-13105233045895754504253/3390625000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357849874875181183464604140588535405496679445432154627034239467005601148037206094981743087984083306793212951871649223862316843792796940580693224366655172900301184375503966116203773370726492945765289548971090566439965512631354844005189720789229698 (-5245244338080675318381/1356250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357803068539494243425905363116957017726565143274952823707155928682686257969892371922921101653709926549613468974699872934643496789417427151381963731196950393030013822294497105748376541496922512090809320425477025113065972409437378073597492792213778 (-104903426601695612453229/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355735228704291944106357055297076050303011328474898909868806924427958563565824801093310745883815769947731343868531943216794893957726807717501361590275669155228576528113130748763020170819543201134486522924841426639762469414877493341162378753294610 (-52419410692778678463573/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357774885759742935994374792337248559542756672619031276234185809501398345943359823715703460540743274945042801349227997721546601446903324667095527191177626711485257399934277381292733164412839776232597810351821924311976346078530340544876786102894720 (-13112817937488906506067/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357780902600891267432888097544484863451159164957801350567916368799920912317901364186866057721725578837718693829120916869433042478822156267373081269233456543007574034976400524940528330464207674549758720103351256838959463516821511561082917505085569 (-104902732990780361091723/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355697616935381044367062323762374564542255840474272385320581173091156747424666593123387999783524708087643626711703065523702596969910294078446440819099544738176554878203271059297550236869229221184230095924637552518343587911018428967293545932370048 (-104837647938160464539319/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355792636141049852336903802106983794635357185492892946151978413463265703440991555002759413816818528879336990995372706119278943158255805703846051405704676880116121765539002432246084671052771298478129061325416655415302382147148997758182663321796738 (-104840615483202045202359/27125000000000000000000:ℚ) true)))))))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤529) (j : Fin n) :
    Fin 529 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough529 : ∀ j : Fin 17,((model_packet2.core.support (supportIndex_packet2 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet2 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet2 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet2 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet2 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet2 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 64 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex_packet2 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h529 : j.val<529
  · let offset : Fin 17 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex_packet2 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough529 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 529 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3354225730890117361588313165632657022369172578225111712747338397757357166831437083826387625122452504809106154382763461453779683572507810625287406787545507030114858789819522704848807088150558516060552759409504048347623241884571682899357164722782337 (-10479166290981295840257/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355517346123310787895906922442498988093479257950438962703950403758794450163910027026262960625934393079101153321115612481889784353131888330481589357614024193090203850364872558961520592331332947171102229696547900463464615574346113118789871337074817 (-26208003779629835159763/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355653232964311983729343449401468575697188433815168715823921607429712506590816219711995692074740432374362912943003396784233011149696810158545163933369048463460095520474535959208806532691695650999003494792324106175874300653387893140182798565048449 (-104836260119382171293853/27125000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356922187367207128606503085249085694601148676068284421037082818061454444073479548563539193554151405129452163293262435822375900392253066277662535808406464296791710381503843603514779904292832764322430297036024906083595504688684477146324920169009283 (-10487590380221205588249/2712500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357549058864691594938170709604902181802392285469463770960358494688062524956127927424224558979543119940683257450684496923732959722945159547073332370972793650110166511293733917957293355188388366299290331197181132219453975939767670778767596163776774 (-104895489044182627770009/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357484228052490803838296082003541707760706348439566127382595092426662081933091070687860498648837606449376145578504961309204075424302192174539729550000228038785908469648823071841621348822764939395217757291037949999508106470209159623606860813517063 (-104893464239956358877549/27125000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357875348774069597930689958821872547384768732463835711096485955577562291763003810842901646437678322469068902598472915740860812658466629682098318609947152858630476749235329995555273951316200829107134832808893219646033953044873437252789135821721731 (-13113210599680249694337/3390625000000000000000:ℚ) true)

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 529 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357889466210876313343857194469131807481473325501382952668164622639476088388326265180261471200857297347334400261584114480350231950046781823184930880136452477823534298009415731760958704573570516821690467788378841100238441633297218455563002423099654 (-26226531441270977359281/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357630976463876641666419846942392597899555878656009454136795179824958801548115470970803505006490277723561420744318753254888529011396255805962526422157195107292168761297252042978933993797189440607615060201805166304276534761395300549670988098650375 (-104898047249432408898663/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357800151283179579224612974053936488427993067104572976955450462375515846999389281115852691042370865440016345212208713072234196544514784018231745363110234347045693681370553972595002421148876147058625121916456383652963757283626782070061326227816711 (-26225834204319747187467/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357894597456358108655835702489914483934632067800853874889119649010859979931390471273511579691551491265646457564381718888111841664235087356800651440359728374927909207637091286260263547432416125511265832515647078333924271597595566395366589816193292 (-104906284877147283907449/27125000000000000000000:ℚ) true))

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree1_packet2 packedTree4_packet2

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree4OK_packet2⟩

private def packedTree6_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357219148431852151031337667236037040637009614083494617345372085158684258058057134554488764404082626646674103950137897504045386648704638141509360904340041741671115535961257277065354360556505184902818804879164441683369192699747076649183421870907522 (-819415484332068202839/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357321460778307375104809764038371145545937996113474586327168576662121158622723065788363035835428276673262101059890911719355136503142119712814823514244269908884282024212868647708062129360757549680854880905119273686097195256562653125233513364848769 (-839107052286789407133/217000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354721872839013688550367438350750430055362761010538322067307674937788822612596543116893317752181991627893578650110941365237077972736140665503612368840936773870973778508087628984207223995184746485105999261948425052691173891844628397471071651590274 (-26201791187203826711787/6781250000000000000000:ℚ) true))

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357698255687627135840491412891822512236788255853641401724565420523389105512730511846285823053952837541733131154798264667945448637840243104826619604071449521041325270791785527514501838853271362309051633820667858538068089426968143304085872992944258 (-1311251874645455563467/339062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357525434297931355460045977853257762594820127515473221200345577402637703202267431435650815678976397316465735611025336265617407841361309724934970032371139338501648208353732933360382646271579369504508020245311107666596597671120872901287119637065858 (-104894753932698619346529/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357788247835539613969697484570252905407348128068318696814843694072308896234975388355655705825059187114931223199158148272233791783522669527073328220371240258785611444849133972351704176625913828309800689018502968062002501080883058348910889049366658 (-5245148105716667292261/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355271775654274736561353979015851904525359218039940043946609719758190816158038493644406668418938911690932796187591439586065036174607742598263698873093429813331350339867603333315559636756382962105931001684371589645266545523928483555624716786339970 (-26206085634453847654977/6781250000000000000000:ℚ) true))

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree5_packet2 packedTree8_packet2

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree8OK_packet2⟩

private def packedTree10_packet2 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357106339172052813399081105528827266808083381591086607824273659819868082046197891927891301164363784041265811634455328875631480651302866185693240027576179735928343666727792120878008063206824550924764065578532676043585192714327928239774193132089475 (-52440830122571582979897/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357536035399002521646210998278567000972988141260503002505376019372673489870707193146680738171413115691013147494714634294392300253549007822397433591276253335149873359521064547818035576122102283477142076897839858148874683904770463746254019976577286 (-52447541679748603544283/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357492250507355588210051764201279885888078023134588194119967206891392158927060623885561300302175878296479608442231491133386647976371102501857786713610831779324343401651272429554243053739981176705844897195770740650933230465600798374996061909762311 (-104893713348346933669311/27125000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357537858684199350748349640332931206017764420095466539836058235503064112291401557811950076215449528339128715808205225549163435329729569179214640433113864253561938397263648444185541258743551049663788243610625883630695821534266778863155311086899331 (-2622378475734940288827/678125000000000000000:ℚ) true)

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 529 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357064247330945254805724201700552835180618536035952678180063831736699355574439006821288648419723599458297897373145670247464891195456543144337570959845189292131681340106076634647199167351893001725150832189224034575009591127977975357550990645870859 (-2622008559868994298141/678125000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357513608991085820742639929423891616896871382567441678000817494272205201491818133869804108760965751433063114665853180016710856927023603358580068223093434528619939020400454592269375022312297020099526823362956220594991929188461605588201607084196102 (-26223595445747307004989/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357886184297523266325970579051963520896556339566851205837767587323074561439445075585126964658625285327774781702284820034541017972716376210504877875948851145522328019460576960212124896250822453215945582178948119578204381947712542498006606467645702 (-26226505543233599209029/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356827584912440491513649790529843476093888589553877451724952653707068182893829905857645631696142966311619070326523744569937783830607250324282600263318381554429197962984019673587035745447169182537915843989924178893352144418868734099080355718185222 (-209745904586397999959703/54250000000000000000000:ℚ) true)))

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357875166445549513027255982197672984046298368724391344108745379046487540725447091927984854126075606457564777952262872913059294982919170372879264837423966350330701824823807368127888171440584819960456909745266247366771947247675771974123127245717767 (-13113209722040468198937/3390625000000000000000:ℚ) true)

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 529 39 4 :=
  .split 0 false packedTree12_packet2 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3353038016866191400846970601954412682848164841419726717942406086013602027961491353342184720830483057329526438681987299393342052557621570496242961759572072338765459429667591874893412947829798754322495902029309571962102493772506747862099699320570138 (-13094319886769424399903/3390625000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree11_packet2 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet2,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree10_packet2 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357900458015918249831880687849152355434067476665803697907970707702995448602305538332567849324517021646373202384652855069124437507030694105082614660706020894373102492765425566170252067798949602125164646984208559009095036407039226798312176634441859 (-104906468986711955089221/27125000000000000000000:ℚ) true)

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 529 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357885923828208882734875190665945396181836921832052087485736376985491066585974161092333258147054587091294794796834467253029659548848808278618493264290780552401707417303594204357173412512547063573964465890068205679555327611183549257034562741289222 (-1639156450624751020419/423828125000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357486754604834342772825178062031700294397847613464555825254828367519941847598651087929548987696869529826242704208153456603151422926340335421831042100526318928200923508099532629162444389238799988318601013969190427656431317046588135753061629034624 (-104893543409254989677913/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357775901590066617852299403221240572158123460389066036826970910153267952636402799563386768641061798796836448234284143803285686976923634821524066739535938381857589810066944102804650107110676424707186969902804376750558025832647663730302699490853127 (-104902575433543935172113/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357727975236330640373416344726822217792900199675016013517708213844364450874244321822144169405674820315133107291029809717089869854411282204516470743643904659451620112422615455429121446177980508345658345470748414180849854176556990860788521182249228 (-104901078664570426535817/27125000000000000000000:ℚ) true))

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet1 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357848624622475184035562749355430105436012952965176649875150086142709191262101931200340397422018474604338765966584559507440145002933890202651250780037100258096242583796162112198331274522247369204125814093510674378612225755909275104918914275291267 (-20980969752517241105463/5425000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357810752384251015147219895299147907406937231963952101493172519851616689039622031612291425061205997000686139399116237034515807454462463176601678981087828204562296541509893192360883587508214763673030122344191600069331946185469812598709691864486017 (-10490366598242448460833/2712500000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 529 39 4 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357888528521347093455322740694121933858240633436263968029137405022226447465555210180910413658705750815924182003108886806584135662552112297722090224202249822716797385266117435548685972353704996926142795569906030912173130393026078223055795003932934 (-262265240680086825267/67812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357601986229253090003796226425087622186741908997400173761129677274155418170668510685601620398419765653771098734757592095742754513780686078859514203248061027159093697119352785179645431449255914186173997019261051473377005761031079212341960506069123 (-13112142807023390551353/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357767592618956849576398504366432619779126855776843048292237155455267353532944196142633702995771591363293245818491262447323678369669760263988397915298346704046951132959102648031684848551625529310002896133418655780051295002991537401450923330715910 (-26225579478962236689201/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356844645652493425971795160106860171946043052025395671146678747626836550625954957057449076475801590792615692234777824428907570158025264772842131028816535308222164887519231475249047075590205209782994443419964128446454978881650978070034911548752139 (-13109185414824166130997/3390625000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model_packet2 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 529 39 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 529 39 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357505716770877965120491536955857241393333840463756857785934637801827587035182364251661169225427956194543327495086270777307382604951027328454207664546825023317693080562031584767350415485534640004592446553078627762752979029522353830085464284283143 (-26223534434317652667771/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357863940218125634628344289549418728975734041933947241568661400494748257863332811765391724793903428832497217625226094290887025624630871176933748346881097947440882275619632839314763307180175451194076966436043943833877914928868173361929313466007815 (-1639145731053097763799/423828125000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model_packet2 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 529 39 4 :=
  .split 0 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3356077277007152918951767465690208005558577513492343924078021041486064000685762313498374528170988765596271804138786496579410311737693414017129894524557471782872994831298408798848156398829294528488967175111558961584172912978243555214429665625161859 (-20969902120813015435407/5425000000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.check model_packet2 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 529 39 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357738003304910677177370223730368357462101451038190981900274687577857991723884021170010361986336756573992554591296953757511272673454980611888871041599505543718884815233019218311932873596896278175101937660066750991785348375508751758006584074387724 (-10490139191996779855473/2712500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree22_packet1 packedTree31

private theorem packedTree32OK : packedTree32.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree21_packet1 packedTree32

private theorem packedTree33OK : packedTree33.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree18_packet1 packedTree33

private theorem packedTree34OK : packedTree34.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357233344009453767280821968731873614859273445937575741649884715948079367642192016700939685295447469372066955882511666828964116587047278096181822977756451565667618348293848976628525246572403077984296739609550986376888085735391465481337734954274946 (-104885625718548368390601/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357162314027584826636723274149595392874314395829779207638790078232966111284141127226202083776285748315834177044149492676580571917611653885974057172104112409149899420225215749505083868955915819555775547258759720867580480784521315774807400219283586 (-2622085150480602632223/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354739871268596355013352070409275773929666741711132127008716743651142803692865452500808637552406883966338274966555615210685728737773810431022553939618883620546227997826270747436120403458161767764054802410207035663661378070067691506036987689971842 (-52403863065294241198629/13562500000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357786867348177260843450977301661542913739233565364016971920937689928889029469190147950427183318563949708299039579108244020092896713405713908297864584124166356998752005758367962971804943378919956385985703627723554442695255226504132860366087061634 (-104902920610830373161237/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357674005994513802173213638996055103062278309050596627572864768114460124708434299886276253945541581707094830827062406827013548867438993253992127862885361601960403528330414082338657360637050116289561719348418758075269218161949473059383297589461122 (-6556212130372632752487/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356069645256259119192761269657785696796533788011334628911179297015439545471510639556821808255918052791468420238079972489730568487224743470397592514101504012168872049851744233034036282580829388092603470523452778594341804177667416385927572878880898 (-4193970799965406163211/1085000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355940192007308864360003503263708841342542950365192129875896860315037973940476445053414673700057649934375253567887448948617641438604233042502734556074994914159472159725008173908064604750676026726801854636602953130641022676267924947580331123589250 (-20969045590459362419421/5425000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357451252637365689371276240804652630997372829175776998330558470035012188738172350856677863238687916741333969674473679259325223769593725341849470046324713496192572898529711326301592556465010994056792070105177357288237402266917146254304166579204226 (-52446217897132460816703/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357675594857327875564525683370503167427869634420865131615544542205197091164962642757228622990204794814743361767083902010708319030111450771175087821474789572538841978064393574762086417101823055043270887734958183517700690032277383880586879559078018 (-26224860698133024906801/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357103135399492799299023415418295495247187849933544593729129277845416345914995222441686702413770796931192425184691009775188757489783770425995190239019734100181730711570185736683660302435080751882470637302887267430955363328061587621809282887491714 (-3277548692926565756787/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3354741590366066742529021058814447312025593071621988605177017013200964240493644164175342751756733053555075612123838342059215522896605646771999168208244920794001719450291160871319642469447331473514030196749055235205458120704997672744854807910318210 (-20961556146840384600951/5425000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 529 39 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357902724098947912481079263778258712932027295616888643939819823608432040229027327670902633281664530186007042376644122284619622131863096741143393676576297953770480536249428733405548176957889968201864141050093578724360147096478456776690760968089730 (-2098130780809041373173/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357629595976513598915896835496122788841013096686899181528225322344807135262822447460845753681541344755867572038556487950503685866671915766154546400660834431461824913198702072886202889264836750427872310000292784514345048887371523025575392678219904 (-104898006897779283921903/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357522543088548778854705278841179556424682175355500892356205409126174765687823664305447853876468939133429492303220886301038720325785673362443963987023226561966375356177445405833979296023854335843833956180208198990863729905996839988340179569614978 (-104894659947409467124509/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356320216736120259264147058409966586392583090408951944821109911606900384618071286308885395465377513897661013347683638754068127389699329263533006640222588110234157859553420943073709842582557598002482412897329172271266490900948683542160089583612034 (-20971419549368332645089/5425000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3356520048793655408905752887041687399470102901987697310592069225352533292881647474398909456703970227552458476139050754754121661841295725823622621094554673138318783563149183490055340502329441609403236491453928941113868315366925082258781432377180290 (-1048633408296185632971/271250000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree38 packedTree41

private theorem packedTree42OK : packedTree42.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree37 packedTree42

private theorem packedTree43OK : packedTree43.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree34 packedTree43

private theorem packedTree44OK : packedTree44.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 529 39 4 :=
  .split 2 false packedTree9_packet2 packedTree44

private theorem packedTree45OK : packedTree45.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357898660777653354769361252923984814640818334793918787655572114806383826124670332441386827894916566186397652962463908072460470381738492960474419373588022932386190620551766274373526881028673722465047442917625336440546899496572611436421385361375515 (-104906413389296466664257/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357872197095372427807802913930261470769274966457667664702658539480890391999463764794247911551404361944983692834222319547965959351456669028522373856203512009546516134867955716878644380709741385933629047580353402580221308255462023886907073232228482 (-26226396480422187607989/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357842034748836504744953251500926914416575973450893310762679712970241341279641531419264436168461664528641854689428091960135004688967566597703380605437600932406893235791950091224482514358283271150166937657131894283148818748199226410504008799437068 (-13113080305384059624003/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357867013756028735760110647752088312748314106018588164775622797424711473510949950821305449423315134664306849220536328450971047195020279318178520661746893753464529321286463707616353846751673523411112251395186030260391658263574860983322665795535123 (-10490542359881407205889/2712500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 529 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357662467203913753302389703616405070246832065767698968237415028262514860500716976898287417869297761054514049958403325753463048478484990099579937664546896808878285805650367451574890471843264974761105648164179513117979127000033369652993132480250139 (-20979806807970853296117/5425000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357278066590630804236076557494245383048322642214357445086463634265131658569918854924118106803762336743019291964483000729457428185304370647893286793230303602685267503470690386723872165569220751514956423059828730456695156764779401528881368692760707 (-104887023046414652116761/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357842060795768194155469290829369773422145231289561691633030987431144422757435605783649977077543845575836181522447560058692091768381577168685391034846422836238825310816206673532090329830248234026282575663198337815239653544319396344009752750407948 (-104904646541267283370599/27125000000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3355837749426197054757401303545518511843240093675230783948502757879537626377450605325919246353912868557418369598040662340818311642942559841019278064988746052632887027090010539487575367874408306616115741636552898438928261465825204437744252364468355 (-52421013843104428535301/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357862064839066382232910855603332658295145769791531347633323943652619933023312194357177747833842965055624300659278108610015969644580333379664681828936536776872298572006524049713723944267509035858074617083792807338765497041957709243722398374904076 (-10490527049244954143547/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355291675509848286406957540327908913472446539886256545408498868246122790348575238921945723290374998283475957347019521717027873232395488641483634411292415636745744635899230473578877061995865646014174903222217288558480022193254346358949827438547075 (-104824965386825223737367/27125000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 529 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356954146952008059762690401245335984169992352422785985462521076584626093747273028816509814953637502814012107437446737401443542463023358063747808628883835576653625943126929663646822181396436270755074447251795179865859500331601292935770017080795267 (-104876904988397342972691/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357832918322853644795320188006733194220307149913944836447843480363407733165856711598673874662613261216408310474569437686487881716156673866446992363263147997982393040255437027647377375151009584944188424360904049648336792975334386254832815139275014 (-104904357857922136395429/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357585446427827118301224219588548211483433550855244581929048590002918725264522850280174873422963231638189675737444885544586432275546202417931873655489878563375239671434220649028301392368665994228401721757763312238232158440701923367979346592874759 (-13112078326815024983337/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355832644227647108498234227779387869091897657907759983434772086487306875858554604658383330803021966687566948180234436492743938516678142344764310566920775900122667714623931794781369508644703610432711636585154838281038428379516696755972967483392268 (-13105233045895754504253/3390625000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3357849874875181183464604140588535405496679445432154627034239467005601148037206094981743087984083306793212951871649223862316843792796940580693224366655172900301184375503966116203773370726492945765289548971090566439965512631354844005189720789229698 (-5245244338080675318381/1356250000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 529 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357803068539494243425905363116957017726565143274952823707155928682686257969892371922921101653709926549613468974699872934643496789417427151381963731196950393030013822294497105748376541496922512090809320425477025113065972409437378073597492792213778 (-104903426601695612453229/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355735228704291944106357055297076050303011328474898909868806924427958563565824801093310745883815769947731343868531943216794893957726807717501361590275669155228576528113130748763020170819543201134486522924841426639762469414877493341162378753294610 (-52419410692778678463573/13562500000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 529 39 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357774885759742935994374792337248559542756672619031276234185809501398345943359823715703460540743274945042801349227997721546601446903324667095527191177626711485257399934277381292733164412839776232597810351821924311976346078530340544876786102894720 (-13112817937488906506067/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357780902600891267432888097544484863451159164957801350567916368799920912317901364186866057721725578837718693829120916869433042478822156267373081269233456543007574034976400524940528330464207674549758720103351256838959463516821511561082917505085569 (-104902732990780361091723/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355697616935381044367062323762374564542255840474272385320581173091156747424666593123387999783524708087643626711703065523702596969910294078446440819099544738176554878203271059297550236869229221184230095924637552518343587911018428967293545932370048 (-104837647938160464539319/27125000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 529 39 4 :=
  .split 1 false packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 529 39 4 :=
  .leaf (decodeClippedLeaf 16 3355792636141049852336903802106983794635357185492892946151978413463265703440991555002759413816818528879336990995372706119278943158255805703846051405704676880116121765539002432246084671052771298478129061325416655415302382147148997758182663321796738 (-104840615483202045202359/27125000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 529 39 4 :=
  .split 2 true packedTree52 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 529 39 4 :=
  .split 0 true packedTree51 packedTree58

private theorem packedTree59OK : packedTree59.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 529 39 4 :=
  .split 2 false packedTree46 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 529 39 4 :=
  .split 1 true packedTree45 packedTree60

private theorem packedTree61OK : packedTree61.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 529 39 4 :=
  .split 0 false packedTree0_packet2 packedTree61

private theorem packedTree62OK : packedTree62.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree61OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree62 from rfl]
  exact packedTree62OK

private theorem numeric310Positive0BoxG9S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Positive0BoxG9S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG9S2Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def model_packet3 : ClippedChartReplay 64 53 9 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) 3282673676565666855895607792108286657365048586496767500638909031322514332630734226402154331298023888225222514840172389404904639400194731917605451584208622383872791746891556621226230780817950862251207317488764338598033798820373771227928902230864692607760883832060744846938169842006301459901654113698012055741634235775651999108161869257042411731862097649673300127861353392230565600678184694051689642727336613019266195662587624296451993972699858904002885457478006306257026334298269908523293339277225039773148561185353521298355339196736731263514878073290485001955800771188902230746770178723068567771309158064374790760818377354048441880554313210607395740951343715275585006910102469397815439212852595573391943426804592572050125389976702868152124265719805912071478008471462143047108079252300878405998614967595549060174719898214491763747576661959335044182395068019627612705917035102960375675536256614289312034160224933845949675717601349513643726020099464490499042871492789490731184510861800866719658240142182991544226387039964762208260916885282517297472698607656611564851269431123954946393982645575906202780130326849775468477738841354516059089839672792937370925255840766957534592101437312505299179664820478388073564580825192616548308509615108142928010343344774397972056636809610258880390750689902242820521251559774819384346492328951818753471759366766401486024918658660173462340648 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 53 9 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400789517552172104945788400426410010615045694297917186707411392481325526092555794813826317598159121994212007322067048849207759044949848581188604500949690358868528552628644710410562309504843634234612704237058851630871486459467410193532601736364161 (-1542090532846155041891277/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399204952481764883729332216989788039244207107415192043483364037166180041480460883685869717683852113351483576268837800686841830883761701066801347250917386473525379436553856168922063644258344523636770275000326275477781646963901030638710610138321154 (-192671499922165247481321/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398413516471831238900759011124548063931440728286824793524834286556201928318556372211763834357730108020795421197640866936513878511416636424385467585245370789848630738162095245023337974100979088953417829216195617180878240718625035489217018005667970 (-1541013111528190026893151/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399340500712658399110208262553294770877570070929159179616815162088241099444935875953240796176150155457195463941061896500209177675722060545819864379966522643212805979203355782662273439291519812251790971106669250241779147658785790931016057579196674 (-1541433470915869777864389/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399031115261745659386328541099263340183802739668711525349741815910591025184026046918421779509345692762178362735390544431618709310525642245731976781310943487482883910188250230971224197920437481751141816040318004163146612185199645319115033581015301 (-308258637037686974026041/78740000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3398256531616413128294580679471132530524351497243325977990924769247435087376195504290445325473409667898212150347574370021270552940199685807207354144113831495289670988367328305582818540485182083078800668946259413005216446400652546434727931829375239 (-385235493354223342191957/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399110558402449324886042802511049008679575603826298510494027036910674532023180691860878693579631659778309186051312016064963064729338285021186885636652856189924880181881139839883758472256401427444210427627914551593004329628668183081726779895161094 (-96333075452532976122657/24606250000000000000000:ℚ) true))))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (127/40:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG9S3 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Positive0BoxG9S3 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG9S3 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def model_packet4 : ClippedChartReplay 128 62 9 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 723125835181779908752345141994388312188255543968023262242055992294725194426557906964263563574175095836695769383906880244238523178282689716795787853087605428163489945505501624490710325670100003257253249004188229586474380741696491365519543003527591992689698627685133837959611318903728056447894713321596304249623506988591751590138000109595404165186404920124680211967629038040846465811269689685636272289580692181486888672116420437995664448367848192025535660203876798876306765496344902492912448881142421545988537766056711613248639704725578737892478534616487183565342422081176839923849577189624478128056507564905568547882680234165119335290905353056410232722689672222901655469197369310231076172166132978141419486441526147289698686157983551555489920186111078492185826869549813042362148743402439828988767327818884181101583907447330661407393516946832712686673250125073842990836242006571525319340997395459281784485658532075143681614607101383167498834044470887803954016984869272765171172385941684071590540812757264135387328533527558992692824493670045692879663952564886706979524473577494858726711511440620728639612510949546554849961322268867709470905945681314936857034919952166073117046861893689363147811986727467698644860518050087686481051937201890292218905861114821744303098057271166662810149585172852249378227413695258656919279907447587026263702359756246336319347021408934068401705208547530265392081884337876569582153752067403022790181453777137972595292662301036821631383042042679022331470504860511603965128480062904949856249462906141508082361179659619012581441160387208298787530280947758800440891681327710025767268 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(62547765509/1250000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994142128929/2000000000000:ℚ),(16733354171/625000000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16733354171/625000000000:ℚ),(-25176094143/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 62 9 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3414370569901409108928989922197880815222762791959059786256893443369638715950629829973933501621378984101555589548136412282987978230194068015188222965179952015462592829262307931947435865998016360832373338258473891366527177399108930684409415756431489 (-51811478319354094493559/13175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419288048217138470867241366248322439267471346279861118900126126957729505962167141827253122971994463706068356632958431927417680306564810398952485045733161043974353428842801420752581372188027566199644664096010124256212412646407260438165936349958273 (-518860993315740065671329/131750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3420838778323684403757626094035404737912845997088220987515057960906161826259162620728026012977774242510343543205534537873940833573132685471642295599212217129837892376441532272051023807589981041563393118493949250345916898833734608627800002981007619 (-1038192608813680530595779/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420317995977704407522278461198195384544072969956743813187365993723922115952918449799338541659873300196972563768983063762515315650165022682833940628323355970837296003184747874459878394301963209218097219105992632274126540661775193375137349705142534 (-519017267123563869401913/131750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420432602475769390865793083077039697117618175713546581438257967432041452186342600126602233885203555232042701048261081869490962330441143143067817150485941378809409146405860090170130204972989772229941138808276512137888937917258219184619327731798279 (-1038069338984531560286937/263500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3421183275038095762277759753144221548966344191247670647637558604567445707379244243293797717840299285006001033113512551238308182880557249156792808287372283521638410723452106184402722279730537015030411232030660061043530401157674626742445850434998531 (-6489357095308953207327/1646875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420836850850762965260477726590580006482588302714181408253919288243804631033037065481330325808351772691586122284450158804471502302088082642772002230994909477391328287786274305200959655936636604429498771283522763260618934714425972842230855544606982 (-519096015264988894588263/131750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421502766698383977274145795272743454494866939595908279752231825223127075306913321852288636923571432156554812600846143303626882100804147405103616978783832180437730490941823302031864353519045484052590402250434965593435727383057687110324181072089351 (-51919704734496452936763/13175000000000000000000:ℚ) true))))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (51/16:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG9S4 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (51/16:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Positive0BoxG9S4 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG9S4 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-41/50:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(-896219/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (-41/50:ℚ) (-2688657/5000000:ℚ) 1 1 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem positive310Goal0Diag1Max (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X (positive310Order false))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases hHere : p≤(25/8 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Positive0BoxG9S0Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(25/8 : ℝ) := hHere
  have hAbove : (25/8 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG9S1Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(63/20 : ℝ) := hHere
  have hAbove : (63/20 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG9S2Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(127/40 : ℝ) := hHere
  have hAbove : (127/40 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(51/16 : ℝ)
  · have below : (127/40 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG9S3 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(51/16 : ℝ) := hHere
  have hAbove : (51/16 : ℝ)<p := lt_of_not_ge hBeyond
  have hHere : p≤(16/5 : ℝ) := hb
  have below : (51/16 : ℝ)≤p := le_of_lt hAbove
  apply physical310Positive0BoxG9S4 p K below hHere X ?_ failure cut ?_ hEscape
  · change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
    apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
  · convert tails using 1 <;> norm_num


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(-41/50 : ℝ)*X 1 1+(-2688657/5000000 : ℝ)*averageOffDiagonal X :=
  HlawkaSchatten.MiddlePrimal.positive310Goal0Diag1Max p K ha hb X chart failure cut tails

#print axioms solution
