-- Prove2me | solution 1 for Hlawka310.collision_cases_56_228_61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:35:38.409163+00:00
-- url     : https://prove2.me/submissions/c3bbaaa3-3adb-4599-9f76-46d76323bcd7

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

private def supportWords_packet1 : Array ℕ := #[156463229115392975195377344935867925885091901163940111879347281692563584654876666123501140522280204528041708935668330204278580014704905317920375489392736915628600051172176247765945802307405266023126413512435383466839796659411671386454225333562227105733553311536736361193371433847492862295936102415547491813218427504874827475777669196376288445090133797867655238287762714453986709665274356718188547785078384176442765,
  623750045310731831428091022503041617797361200744771720451382851594722538858352232477261879996630098313114194268108394645973675619192063506849758793402859957436164476454931202558816612326454272295465577874950482231281917436466298962203579741890770431338239648579675454633319849876956377864880528864723858702456240911140874708160579951326282701499388158629682039738823052727671444700903957633705455117667147183351140,
  14513846345371813488204992252151588714277174537109804791734822381229361829719099237676393456538819317148994770780344161309854912804555031869653872623183980275316400257469975643541618260005881983170353357251289552372416475836592289802105682721867521660779946603508176194200063588840594998181009058152508937349437450054010456183460908709092901622218409987529818486134322483607758336804366238646230127014899882478,
  620385434693560272447042448885517999135063143305150181106808703342901006513846283532069826242577331431501474743461671278719351666333697538199942867239817128102563733000167521031240450265548969952589700397424688559684782834268202086591197744573724295423031976503267394302434954547905690936817792093251501482570094278676679721607680966345234842911895600321821530173001693465339790516209437495122740954467796020229368,
  66816045692285386297512289372434403991106050024875586443734852163316328279802366593101207082543691941385742248807572259961011146653825088699568058564742493573606257853549507153426626671872313422542819392441774515129730705368922277676481565672210290864830112853421027159735445481702006874040709775296313316287434865208497760991075039752636124530572084274758139483636427638005336405433201268132709163985113456302524,
  32115715812412912840304520334907236500673747605211541564054086096399943011053661563742178864486870137012262903458766215625799849223972742084797193559093504020603311803442712304299503671936767595340227202302869373782585569560743071689897645074119147843169434305436191849930352301423329894542750214925043393175739910416221249230424424992854187664718292403029926323278079405414806518281353452985585025061497380599,
  496035269372172603400916589019461997704843769405855219211674526401431256148371544123915278177961893126126343304326287314348548655971441831861988399686671226293764113566290027148146321681999421463236779960311892104047504840210554402329719168371075384939345736696770203260550469836121651041179176791612294341730413855471136307711310693390555511571049267328944539202135036291969637815446439467137781111562187739780977,
  169295931443777804516224533406441248967317135053261444166855136584579409296490258583635833202144267132281300866903586231200041661549314463657731301275892918611313913850679964403363836315287930893383510717817314997719982680349010791699093221660587114150431978385596608805813267088250092733554235429854587303851373203166335139393652506959825053937551264899212352812166066324723255860580834619572643537963019848416677,
  129977965263471144882876733880014044970438148274118031841382005311890847561275517833065287899395614114921701771435243400926654134325125756849716539794477716298969463376346485036807936453260049125360719617447319332632678646100460464779592598763940393778500226489884888373410411476772276503910668303552326591237730501315108521345081333283347826934796430993617470749]

private def model_packet1 : ClippedChartReplay 64 142 24 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2969281283726894694042418137680123285206811241372830321192470387924267954651652611435169605266977940350371802681234817963673794353387114159158265337463190493959808422140807224257215480768772690024301214930098652227634784547536351332946821041410178 (-187447531654915904487/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965270837702556924227923146576296145800621167518161144691749507026264990868041983345570689281806422391879077504736141624854810146276824426965488668870738905305306019293864512679338198858781187871135895176143753151228253603074771242683268234903811 (-469982249786782591479/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3239698259214796481294685536308616114053550045779561877105568208299671018015491952901025034711194407119125440473368572504837435170574324781148209375701615099126418146141960304019779952771733306888908886146325735401171378362429822201878067664740482 (-1865689049013355895523/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1057818993689985041313877291931072560623385968636294396333166686730721462909026211512999897397842331728839207362049819075190811760879456843674426253402546573739320281946244375654670288043047444084733415765113468539826295452428350551996845519011970 (-37349763784391659419/10000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098048873256119656287088324060150989211112812863119874993470160794232861678676720701944442079714595045893566484288831546265478507098769549634074477291217986850131998628503367325121374228059376605338970166092370898254034096683943701441703430086786 (-1877849859857091237/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240815177679235453301154273996348894124612723240137635521038642355286552747781654556298327235182118286372185498207371034124306713265844308427797611664974364159598617759735712119956638472750586157200777906948461995859904483814709285001321664700545 (-58322883974819877/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225901355945226616730817423923871351353518967675357548679547192542294310244305748554077581662525977309817050581527452631790978927769767229694324102447124939098503107751382135758281167835624595524466073030693809270789553139973398789750033766760578 (-185774365219931135991/50000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3129893955747122261938842672658725041102095129225038278090749916815830459020147318210879117736295538719456840799447243634439037331313716175067992246587241117286127947775818250712704788978284666648156143353401881221112556540073217936313868598804741 (-469107777227408709261/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230768407401808037290754196683915553400391186844100773451407574669916267244738938342669122249919519396639464598455709759763793676312041685988985267730249244551775909337274778175201583255776400414353665573190761031377814701693016647922452896985218 (-1860546545172347637/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109534449975962274087289070626375575313296573382386812432644169322876746849549900344602254596560096735425672213438178246976382881149535184210422202231103084196816239054985362561657797064421565419800089499825168462938321752761731776514763557953666 (-934315658698935033381/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2980562886927110959651764417091158952165113546885165379598649743681415775924456495565703503535122788418623339266669778821453882220376655613213950462374554324849483052758648131414022183080337390163540209910564994414356247798900708847215908235411718 (-1879786316375870922393/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390578975519618067269406269523850379566705803660679640566556330714749594211507059121944633310251940075965566508165687069105809076652697206227680466102334060563486539162160840252957265593075316164081614050463488514435587133008769604676339013345410 (-1882799327742116230569/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3048672174286782155374656041563935515365130674441001848729930874597452536656816815249278398725396053762522652597019410346317929431347879002917783383184782268263080630365273105478567274219976819614127349062037186521729481984072375246477337942302850 (-46919255196681400287/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 223417320194740297024552396485280093211070970047705070589981640812294122890423345710271541991526624283654426954334293533117102360797252656666177096756382980107294300713265092690188507510440657265533886718040273741749481673761288711638207532011649 (-941122949125384072017/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1291514822992046610109528747547204994862141047413558964956130419729756814744264937943413701765849922496765188250511640107390358298188582764329842718576418996241887405926943123344733993868690347248601888400483353327853546998377757451941339627946114 (-1867162657749309035103/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237951864559735025474545834705870891157641908394769544992017689817303934182922363141203852495332873880429785463471143347264677079127163606475827375004479892697447768932099593089141723851621872731960243889617401972101655077284505213713031792947330 (-372936679752416707461/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3228457784119226216834584254247593663597077315398142751135122956473867220942760306839244693484803242453665710073721797630317179758366886284747436197651395823997551454549698294012963215688546617340605865054977546352644770117439144616174240037941378 (-232401985503040117803/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 660663927425070799256213868459907696192632515234115098780419864202333386013453807169386828082507237512070493808415660936133000762686001150473093869198995107650520202440697528405608172077572860573710372103396572892896769049961972000612672491212930 (-937602722278549209603/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1309640543928194040201000445570910433854213133130009532068643334842886291909165810449564027625378643928745736055403441439937399456502308731048729018077492654208329755097919132471605996306058929003317183999421725144414923580287797345634471432208514 (-1863015583964968256769/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3016437377608495898147729218632492827953295410610236610718254792492122874559484406141201918880628231218954850396665291353427664464650284391873083276096168379833543775189339284999307165205784221613178959071518562882489644058026336163139007893143682 (-1882123124684004568953/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221504712069340795509097198823276056340062968107152178938581019152143728011450132650470560676972646171529640964860690718767732114588529398232590668095275971124958648558087049804499341519769811107694739215425248222870067840411949757225926042206338 (-463802930322463352757/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1561451935863164262480325874914293163006128859424343081863518051928889360030388145814201316946801043777334181842978305728372914391154629706056048753858896396280657486194041908374453963882115200125786006580859347010765045792872088964914707778289794 (-467660034477692939169/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057115558911797044353506711053748789727701069290045837938041140318849247570670706637615793930487896520740049251966128146476124690051423621365352066060088446543804546157662371899602430748525509939624033905364039966379740798771046047205399666913410 (-940186734949949993451/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3132048401629159271546230060288893314273869004479599784606956442108256858131223939056925568444519674258945075433306696812712000532671535715556357687906794538119117925341242164117769379086294088933746964620966998729673198698367778263971568227647618 (-1803695269573603809699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2943305486518052818326968368814776465580636257715881175491278826190596880550826297607712172569557352844516520168304323954680655216671885315922590092483100436764921843426463801415514876677126889377333124062785667285628673538711219443294852220735617 (-187757230121094541443/50000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1402996731169012600523107467290273966925676687545579218407719528478475590376869827503672511541488990758144354124919647951299634554229219244044689426507634040975089757295997319987086950890024682012954952828526570238803174930407518775794028748206210 (-940273228253393994837/250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2880954446372075443828621405439286749616868631145849013232680215443482496188006815091697335752313452039364637462414057694650276202906845244451576030167530799180166554590147845448584875290459435228878429640537429159595960037941763729742045373849730 (-372041411339691056157/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1083053495231797050542495283593665571522266028219587192108147778747064755262862139890995110347946131655227206869790601870523341748121131419190480980895176316071926334818586781973710610256693193359574083310165168784613193515330497719661905418903682 (-1882959466439436351219/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1004950651475504618344638541723215521359883070933583302300274268223375477985441912742334619584987419953198431984805557989165933161341641651042209410135923129991481003600367268798451699716766609912337471295359563967556495930555064162222933971509378 (-937078095669014479599/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 897800973113126194647018154553379176191952507416119710502662032545832874053613054766267348707024820117753613161786538487369785512529937456360809713180279219345423566717595636794398221316630169395498848287446983296097782541770507548368659215851784 (-465439592106388766853/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3134810157763214508251430618651255940333679825009302068663147001950549002490469463751133257911547508608095903816686107334301565545241527974012073013167760345399168295107661765535029150444540421494782910174732378333173816732356924079956479383076994 (-902642870681668473501/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 673543483818422961566070227274369839098339751562230060267150147554696954266358576026706022786623016488642971023554415097654356229431595738630231542226532749100388977536841232147192993797799306768112342264683386816543622464020234062233021023858961 (-931831073833322783559/250000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤142) (j : Fin n) :
    Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough142 : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h142 : j.val<142
  · let offset : Fin 14 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough142 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2969281283726894694042418137680123285206811241372830321192470387924267954651652611435169605266977940350371802681234817963673794353387114159158265337463190493959808422140807224257215480768772690024301214930098652227634784547536351332946821041410178 (-187447531654915904487/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2965270837702556924227923146576296145800621167518161144691749507026264990868041983345570689281806422391879077504736141624854810146276824426965488668870738905305306019293864512679338198858781187871135895176143753151228253603074771242683268234903811 (-469982249786782591479/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3239698259214796481294685536308616114053550045779561877105568208299671018015491952901025034711194407119125440473368572504837435170574324781148209375701615099126418146141960304019779952771733306888908886146325735401171378362429822201878067664740482 (-1865689049013355895523/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1057818993689985041313877291931072560623385968636294396333166686730721462909026211512999897397842331728839207362049819075190811760879456843674426253402546573739320281946244375654670288043047444084733415765113468539826295452428350551996845519011970 (-37349763784391659419/10000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3098048873256119656287088324060150989211112812863119874993470160794232861678676720701944442079714595045893566484288831546265478507098769549634074477291217986850131998628503367325121374228059376605338970166092370898254034096683943701441703430086786 (-1877849859857091237/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3240815177679235453301154273996348894124612723240137635521038642355286552747781654556298327235182118286372185498207371034124306713265844308427797611664974364159598617759735712119956638472750586157200777906948461995859904483814709285001321664700545 (-58322883974819877/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225901355945226616730817423923871351353518967675357548679547192542294310244305748554077581662525977309817050581527452631790978927769767229694324102447124939098503107751382135758281167835624595524466073030693809270789553139973398789750033766760578 (-185774365219931135991/50000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3129893955747122261938842672658725041102095129225038278090749916815830459020147318210879117736295538719456840799447243634439037331313716175067992246587241117286127947775818250712704788978284666648156143353401881221112556540073217936313868598804741 (-469107777227408709261/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3230768407401808037290754196683915553400391186844100773451407574669916267244738938342669122249919519396639464598455709759763793676312041685988985267730249244551775909337274778175201583255776400414353665573190761031377814701693016647922452896985218 (-1860546545172347637/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109534449975962274087289070626375575313296573382386812432644169322876746849549900344602254596560096735425672213438178246976382881149535184210422202231103084196816239054985362561657797064421565419800089499825168462938321752761731776514763557953666 (-934315658698935033381/250000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2980562886927110959651764417091158952165113546885165379598649743681415775924456495565703503535122788418623339266669778821453882220376655613213950462374554324849483052758648131414022183080337390163540209910564994414356247798900708847215908235411718 (-1879786316375870922393/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2390578975519618067269406269523850379566705803660679640566556330714749594211507059121944633310251940075965566508165687069105809076652697206227680466102334060563486539162160840252957265593075316164081614050463488514435587133008769604676339013345410 (-1882799327742116230569/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3048672174286782155374656041563935515365130674441001848729930874597452536656816815249278398725396053762522652597019410346317929431347879002917783383184782268263080630365273105478567274219976819614127349062037186521729481984072375246477337942302850 (-46919255196681400287/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 223417320194740297024552396485280093211070970047705070589981640812294122890423345710271541991526624283654426954334293533117102360797252656666177096756382980107294300713265092690188507510440657265533886718040273741749481673761288711638207532011649 (-941122949125384072017/250000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1291514822992046610109528747547204994862141047413558964956130419729756814744264937943413701765849922496765188250511640107390358298188582764329842718576418996241887405926943123344733993868690347248601888400483353327853546998377757451941339627946114 (-1867162657749309035103/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237951864559735025474545834705870891157641908394769544992017689817303934182922363141203852495332873880429785463471143347264677079127163606475827375004479892697447768932099593089141723851621872731960243889617401972101655077284505213713031792947330 (-372936679752416707461/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3228457784119226216834584254247593663597077315398142751135122956473867220942760306839244693484803242453665710073721797630317179758366886284747436197651395823997551454549698294012963215688546617340605865054977546352644770117439144616174240037941378 (-232401985503040117803/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 660663927425070799256213868459907696192632515234115098780419864202333386013453807169386828082507237512070493808415660936133000762686001150473093869198995107650520202440697528405608172077572860573710372103396572892896769049961972000612672491212930 (-937602722278549209603/250000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 142 24 4 :=
  .leaf (decodeClippedLeaf 16 1309640543928194040201000445570910433854213133130009532068643334842886291909165810449564027625378643928745736055403441439937399456502308731048729018077492654208329755097919132471605996306058929003317183999421725144414923580287797345634471432208514 (-1863015583964968256769/500000000000000000000:ℚ) true)

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 142 24 4 :=
  .split 2 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 true packedTree4_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3016437377608495898147729218632492827953295410610236610718254792492122874559484406141201918880628231218954850396665291353427664464650284391873083276096168379833543775189339284999307165205784221613178959071518562882489644058026336163139007893143682 (-1882123124684004568953/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3221504712069340795509097198823276056340062968107152178938581019152143728011450132650470560676972646171529640964860690718767732114588529398232590668095275971124958648558087049804499341519769811107694739215425248222870067840411949757225926042206338 (-463802930322463352757/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1561451935863164262480325874914293163006128859424343081863518051928889360030388145814201316946801043777334181842978305728372914391154629706056048753858896396280657486194041908374453963882115200125786006580859347010765045792872088964914707778289794 (-467660034477692939169/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057115558911797044353506711053748789727701069290045837938041140318849247570670706637615793930487896520740049251966128146476124690051423621365352066060088446543804546157662371899602430748525509939624033905364039966379740798771046047205399666913410 (-940186734949949993451/250000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 false packedTree3_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 false packedTree2_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3132048401629159271546230060288893314273869004479599784606956442108256858131223939056925568444519674258945075433306696812712000532671535715556357687906794538119117925341242164117769379086294088933746964620966998729673198698367778263971568227647618 (-1803695269573603809699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2943305486518052818326968368814776465580636257715881175491278826190596880550826297607712172569557352844516520168304323954680655216671885315922590092483100436764921843426463801415514876677126889377333124062785667285628673538711219443294852220735617 (-187757230121094541443/50000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 142 24 4 :=
  .leaf (decodeClippedLeaf 16 1402996731169012600523107467290273966925676687545579218407719528478475590376869827503672511541488990758144354124919647951299634554229219244044689426507634040975089757295997319987086950890024682012954952828526570238803174930407518775794028748206210 (-940273228253393994837/250000000000000000000:ℚ) true)

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 142 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2880954446372075443828621405439286749616868631145849013232680215443482496188006815091697335752313452039364637462414057694650276202906845244451576030167530799180166554590147845448584875290459435228878429640537429159595960037941763729742045373849730 (-372041411339691056157/100000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1083053495231797050542495283593665571522266028219587192108147778747064755262862139890995110347946131655227206869790601870523341748121131419190480980895176316071926334818586781973710610256693193359574083310165168784613193515330497719661905418903682 (-1882959466439436351219/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1004950651475504618344638541723215521359883070933583302300274268223375477985441912742334619584987419953198431984805557989165933161341641651042209410135923129991481003600367268798451699716766609912337471295359563967556495930555064162222933971509378 (-937078095669014479599/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 897800973113126194647018154553379176191952507416119710502662032545832874053613054766267348707024820117753613161786538487369785512529937456360809713180279219345423566717595636794398221316630169395498848287446983296097782541770507548368659215851784 (-465439592106388766853/125000000000000000000:ℚ) true)))

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 142 24 4 :=
  .leaf (decodeClippedLeaf 16 3134810157763214508251430618651255940333679825009302068663147001950549002490469463751133257911547508608095903816686107334301565545241527974012073013167760345399168295107661765535029150444540421494782910174732378333173816732356924079956479383076994 (-902642870681668473501/250000000000000000000:ℚ) true)

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18_packet1 : ClippedChartTree 142 24 4 :=
  .split 2 false packedTree16_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 142 24 4 :=
  .split 0 false packedTree15_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 142 24 4 :=
  .leaf (decodeClippedLeaf 16 673543483818422961566070227274369839098339751562230060267150147554696954266358576026706022786623016488642971023554415097654356229431595738630231542226532749100388977536841232147192993797799306768112342264683386816543622464020234062233021023858961 (-931831073833322783559/250000000000000000000:ℚ) true)

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21_packet0 : ClippedChartTree 142 24 4 :=
  .split 0 true packedTree19_packet1 packedTree20_packet1

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet1 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet1,packedTree20OK_packet1⟩

private def packedTree22_packet0 : ClippedChartTree 142 24 4 :=
  .split 1 true packedTree14_packet1 packedTree21_packet0

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree21OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet1=packedTree22_packet0 from rfl]
  exact packedTree22OK_packet0

private theorem numeric310Collision56S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision56S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision56S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_56 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 56).1 (representativePattern 56).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 56 = (![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision56S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]]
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

private def supportWords_packet0 : Array ℕ := #[642127059505471757180061516964743210694620431103708702010348212660516971026016181851416060589274444725365399746324919775314781994009222863018803318489674872376910508860735571316608626705839047436469216009729606630708592119833059625579113336332842208616949111108273773241851580899801503796573798788413333123198466441976244972662066550863026929153561828402810958094778172370273272681733249629132595130992054077415432,
  615414586190264796481986096261797853215251086068991779771193981301468618502073286898241931581016725703444212613507750691440080205289655783730404749921776155137895534113040301277952970820890914331922894324576401643436612226786065386263862780021276472330739098442822793030473094257971002204485062380020220025164446705033567375246431768432694306459308734014409517058712224718733158910582167971971508754123032653023862,
  552369975626933011026603664661817706190972545790785231914240244552746793386884440292045428628679467002452507780159738082305479852515986383314237348817323974643955761129010803723456771387508709470062541534259948646017285335241456243947814324060090840191877378046238376101058424017875795441831022634529901029836316932099972044758912026910425647623288056029439330007179864475625968832739435203361633031375269346784501,
  617437410734484369148183534162153876828485374246308230956911141811906707023786870423459238236541054452313009485892686363579343896636625917614789779022258810763460451567130167040193610517014073337527899170299464198881674226241430912169466365235005811060299714738714029569600598573409023166234463650348192008462048773823251924217102125236907380202914021089787543717588696558079150970213238092675360515622082053670115,
  399035684999492146527148836826392234868910531503353491322400589619324022438250447915531357631001336516560291177509045483404831427456493881961283768477190933011673539639603821168670750833100505496295939594914274294031638419584586084853528702978562109853256559564406186439210126597390566522611999446335727859863611227664594461124758092489932428751097807134292158216046140164138459200000391259067176420968266122578203,
  1087959106939778460879049893231939071597338153019300823007913568238830939234769805964961091950285466181401479288570222999058180554031100023501687550736908905060820761719311206252620260188140401372715480857348623522803182810868340614287431734986708581609844063122524206400710886163083630728205267221817517571675503573843161506234405338912796981404902409187239520001377222976564345515042578551985574382580763205645656,
  1076939397033277584792654933592566111105067753373769799538081714693110287082741991642304530128032147630582624466574403275550704354841962341628434196251246287381354757885923269517671413216006223845054158070851949974807083136307533101456396231320892550748981974272258969962216062710477127761028822528739866936401770676233970878227563376428922119694621379412551997070926524803404225449458289276386028063921295824258466,
  680956694139310941622276596330601216563296975712110218204873869411503403030138545076052341806134329226699744382557986430294848395850241234701259433470608766299986214776369506090475179178364981781760423175198007481603207412294770856705478649027514487943463005541447349309932769028147694559713579268394238249739658780283030791247324243117613872276706411277649400907550303347694091382684151410272744320910308438223725,
  409588014954830280133311639390526208362768430872843175119083216007046554808023493810634196090950326567734103905040370295721308807739326356733684388443845752104647652786144252074588871530265060186706495011419766038256425224708119234055732664019320598580935840466668081133296256745330387396820612942671481445092926674095977303309020367937918680755795322329887476833316256195179713552960516573758143316062027307998098,
  1213327370509760477941081108282863979018347356132293613361673961807766393971162823440949278766863323243118861209410278901152777005462537082122051112496487545242625249474817856651791794671138331890489419010231754786478181981923694988318476959636492174167163374568240991126337698025606064085695099429588537602087868694817374036519051117168088595048743197262049793556360211798421585902257517960716935474539061293855264,
  810438829809521077304119542698820067818540805503271270835144150752372734665406289723140954085852438653754129240463082499935475049]

private def model_packet0 : ClippedChartReplay 64 165 23 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 701003435177208482530539882490895165390374950073606043919963119067395983699880524520317516539108010557483995888241374988498090007646224544444946071906666348450802357863546608973722041183317140113074832099994287739938153217430419271014308641321216 (-936100037123470859631/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 784160269216585025764937637645104344168466922189654879949081546492113993243976595427466962229305874218507188843484767229480595543900976012023576320579601894844967584553735317290621680978342760987081648098534791073380400734182126033294766989037698 (-376535242995970825947/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1326771219991820688233070774705821438677054432390813112707791100964198817386850167328859850597009429145458092634214984120678835646248455668412018584506122144574594453785457004115936401505549656570558406618397050502778757953332626452574637822386306 (-466718972447225170191/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637504104712031992968025062292508839039336153889837297433556722075265816647235372119934159485727563708239782637101483772163344071755280953467873639226955006483493962098699104635623117380301898193988962901796215366261745389583232210016721381650690 (-1864333879220522161563/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 925821740951421393012256835266232724779832715393913652826543198151084701823068031483850548682287052709827925092890694204743705449786950324679998938002200388050110827446212532501039948007060647921278940796324187942284034918352049541604301553176832 (-375153047836892111667/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 499116274756082152231326878901519467768036215523218556652190257054159103036368317388085537501611101283721575883564084900559848747998325667801027996173305094403890778629989566421633743939878090119664308270315015568286833904183867241669228901667072 (-46955265647065246353/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 637503412794266690810462885807644614255286768441413258956366359389750238727716047405004755174852742005942463177039730337511461919217585283093216596300402509789917353393654467792881678251154072174814073474986186301478302479751689588843651748323589 (-187579108546455672237/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 823939689803292397272611027492035402253780838097190995532684446593513811140853383545128073865759910226568072304825865241779641048349714975860307560226340864044644623483872442521906504759771498970048415969548527289605371177271543886913857595736320 (-1871061231796212755109/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1253340961302437223368107686476072224291061707435486344339633996433795575601474919413221429462340152714349442513622815333544670182608451653110663581734940061969331105597958554152133499699554883943112668285558904319252203279732635282517512434938117 (-464076325502155880739/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1037775932088140477011356011668218608023218317478058868773353755534074929558609817447309445301132474900037748471829276172081025785978208940947810560779229955131041694311251761396253235806520380252866777695532057143426360222707047482436343253487874 (-1875532191338506116333/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 990257968188898584346676818154861311549453527535546727306815742709784729162516752390989920522929248071475836468217736697434761780247829397603940410924792764229710674249055328726853877259205186628357871276184117313089029945520604631878958216806658 (-92789869805542101927/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785399946868610509945322063070699586501815430846457211082004543949299821407808352588606363440761373076431255284015033854304414911668513252661161388795737361110553294821988358611184916016534830357411647015626868433473975819171610026577388037890306 (-1878307654128415977399/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 898168339033287596613295540217198002523538604403263292299154559187352465181388809040847051079419744675200207469793362818118400459674057401855881560215711036251234190181196673740631212477460673277370503671044911672791631827876864728925882049282306 (-466845287746182789489/125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3213478688775183309442213652604333633480683340562418129984151016678257865739669397471730227425996972429404529964593062800890367702974557773981079884246836768854808715419845738160819896484727676406343161790739264738248138416649806999296650854654082 (-231323702759402877/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3011433918372285791132666733645195965743391668410938255609584238293004318353660294645872231332482928385563173161186675891165763776075156493682664644507500024622732495047748971370624236609356402304581464503930448325424041415592873732160544235094146 (-929779175369731737/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2816650667780657005267437413810572471049449305916167026582677501092454277416895767534315089355675124333026141357693144565334560686243426220618895104231169915197138852355200163591735187237734817252776079165765175359183618599960559451779197381447810 (-1779545958246756237/500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2178842949405676749507333333417505649787646521599085760069962901260632136864530068699860510243532912436472988436690820536256567806949111642231751418503266119336072810514178604364550754147508655711691731854544522964803692892047929392288655985611010 (-1876431956092896307269/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2256789355292109936832737939839964413101820046486590519120139390545813515577814268926633199982402585048409800152174081461785813670656383747121652327249069758242587857363276030814139924751512321156603181361913022216566996480824561668924274786320642 (-470749857622658113179/125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1069949570571550391787650784047441098525332115027667568004213482508294758186312940802774315684200807309225878920150994837074258008291639701520237423918618836623809322177006536905625686557836515433528633214529997004864055736224018560011855609536768 (-117584793248412144267/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2054444394005075789863189266252004227315471231514792028620396935221133070310045651062706883837746153032305970704097312215159337233682606698773951038212946441494517093900875899855539240645747473234337605147542919104217663954441591839702583640600706 (-187683544027283847201/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1398189405326082399620003624609497462559032277374345712339424254006179465387408960037320903697172812280176558955683992059221924141693356409453863363433448584028791967211326980270702565884279932927907724621423332331354693919047956679628107793522949 (-932715735577378089633/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1433847836711682012129283055186209178341956616917828330106704772380340305210111519392033837828083483006298068560676787137087850861416899068689222419484365658282555503146554022304403983109180723714948936149941489798622043568572578541180521290035456 (-1882630083024850004481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2504760569993164238396975148391997745669906542542688837087921854337425892016321923694289416849399795715742399302849418115983223359840779537122165132941641084139094681537098150461609761436039948746249540609590251626901679108267340305218536491360386 (-15016667127461415357/4000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1507872486375120883923246100305299467288232997520942113072902615074993856146698105429508570783270458669369465175313133590223273971238004816567229454127202217215553335311437206987679079236405296392513459689584175397212590206403999542471362812244229 (-1879685671627904797029/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1550531369178784154691693672272836414728869422079674033477430639824344427680663782036965902430907551594431856953926181886143201615870446166565873836298230037741584737960801957252713796097232998875997647723532312485584790575133459258672185812840706 (-1882138439889517442391/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778883852837079742358751105997320679307489504067091611065736077613982835224841810122002544149380995854091620866660326914381365335899637876178057573843809416708362137365446512506022932012463517674105208023136792431211183596252434504834690290307202 (-470431746975847588131/125000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1673404459996274713574217523642258099967232552273361004449305561848138045242420300252067049498038050353330752426133286935658640170600767489482592379739947011004217031779657636103019872619843887705420337624407598321476303106345552798895172946395400 (-466233801071472680649/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1926105797435653236058167146374152435353155322362513530460871839641510966112365946653638687060537471385322683653238022657692645337976839712214891715803375322205784646902653779898854775831846594342312055139988191155966752559144063107678231149707394 (-187305223612573704801/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729641764409105284844699618921943514980277588075315611662755998044531506291611124492273141735083748626001747907871245591984424587030373621851986721067030583875765865046065198750897445514921615818169978553756020028310430320982324786140127102296194 (-469075746706982074587/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3104576234259556487380118415290146234676040787014393047153472866675614985764398219972990678591701997205180967347490191295509293883012968105543992063362734644039458336057397580529025472125182219884524877693477130942960243763920054439102239444603008 (-1787874527820864351/500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2352616067927242010360365411898929746121207607262578904567889332934781375890285435059682517967761567813927394884400247755978347054546246437468851778718253522101201690172165547474164557638635570505546325731576332066534592812415095904411483620933899 (-933337928712679620423/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1068470339291637497597886365188265497477283398680114888796595850726338820991584549406845788525446613240911865335087310178853491867344353958430195237976215786808004965872755051516952396526936864340012105220786164465580936310666060130503177205100811 (-375982832725098429747/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2500101841893747781494741147632390220372426684836852375631823717460488368499652946871059584277646889837990071336360958335512245813125282140713655535791155741741109806071104844427436370866613580286783753311844925594216696323227906331747639377662082 (-52969121491927914567/15625000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤165) (j : Fin n) :
    Fin 165 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough165 : ∀ j : Fin 37,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h165 : j.val<165
  · let offset : Fin 37 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough165 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 701003435177208482530539882490895165390374950073606043919963119067395983699880524520317516539108010557483995888241374988498090007646224544444946071906666348450802357863546608973722041183317140113074832099994287739938153217430419271014308641321216 (-936100037123470859631/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 784160269216585025764937637645104344168466922189654879949081546492113993243976595427466962229305874218507188843484767229480595543900976012023576320579601894844967584553735317290621680978342760987081648098534791073380400734182126033294766989037698 (-376535242995970825947/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1326771219991820688233070774705821438677054432390813112707791100964198817386850167328859850597009429145458092634214984120678835646248455668412018584506122144574594453785457004115936401505549656570558406618397050502778757953332626452574637822386306 (-466718972447225170191/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637504104712031992968025062292508839039336153889837297433556722075265816647235372119934159485727563708239782637101483772163344071755280953467873639226955006483493962098699104635623117380301898193988962901796215366261745389583232210016721381650690 (-1864333879220522161563/500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 925821740951421393012256835266232724779832715393913652826543198151084701823068031483850548682287052709827925092890694204743705449786950324679998938002200388050110827446212532501039948007060647921278940796324187942284034918352049541604301553176832 (-375153047836892111667/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 499116274756082152231326878901519467768036215523218556652190257054159103036368317388085537501611101283721575883564084900559848747998325667801027996173305094403890778629989566421633743939878090119664308270315015568286833904183867241669228901667072 (-46955265647065246353/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 637503412794266690810462885807644614255286768441413258956366359389750238727716047405004755174852742005942463177039730337511461919217585283093216596300402509789917353393654467792881678251154072174814073474986186301478302479751689588843651748323589 (-187579108546455672237/50000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 823939689803292397272611027492035402253780838097190995532684446593513811140853383545128073865759910226568072304825865241779641048349714975860307560226340864044644623483872442521906504759771498970048415969548527289605371177271543886913857595736320 (-1871061231796212755109/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1253340961302437223368107686476072224291061707435486344339633996433795575601474919413221429462340152714349442513622815333544670182608451653110663581734940061969331105597958554152133499699554883943112668285558904319252203279732635282517512434938117 (-464076325502155880739/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1037775932088140477011356011668218608023218317478058868773353755534074929558609817447309445301132474900037748471829276172081025785978208940947810560779229955131041694311251761396253235806520380252866777695532057143426360222707047482436343253487874 (-1875532191338506116333/500000000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 false packedTree0_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 990257968188898584346676818154861311549453527535546727306815742709784729162516752390989920522929248071475836468217736697434761780247829397603940410924792764229710674249055328726853877259205186628357871276184117313089029945520604631878958216806658 (-92789869805542101927/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785399946868610509945322063070699586501815430846457211082004543949299821407808352588606363440761373076431255284015033854304414911668513252661161388795737361110553294821988358611184916016534830357411647015626868433473975819171610026577388037890306 (-1878307654128415977399/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 898168339033287596613295540217198002523538604403263292299154559187352465181388809040847051079419744675200207469793362818118400459674057401855881560215711036251234190181196673740631212477460673277370503671044911672791631827876864728925882049282306 (-466845287746182789489/125000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3213478688775183309442213652604333633480683340562418129984151016678257865739669397471730227425996972429404529964593062800890367702974557773981079884246836768854808715419845738160819896484727676406343161790739264738248138416649806999296650854654082 (-231323702759402877/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3011433918372285791132666733645195965743391668410938255609584238293004318353660294645872231332482928385563173161186675891165763776075156493682664644507500024622732495047748971370624236609356402304581464503930448325424041415592873732160544235094146 (-929779175369731737/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2816650667780657005267437413810572471049449305916167026582677501092454277416895767534315089355675124333026141357693144565334560686243426220618895104231169915197138852355200163591735187237734817252776079165765175359183618599960559451779197381447810 (-1779545958246756237/500000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 false packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2178842949405676749507333333417505649787646521599085760069962901260632136864530068699860510243532912436472988436690820536256567806949111642231751418503266119336072810514178604364550754147508655711691731854544522964803692892047929392288655985611010 (-1876431956092896307269/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2256789355292109936832737939839964413101820046486590519120139390545813515577814268926633199982402585048409800152174081461785813670656383747121652327249069758242587857363276030814139924751512321156603181361913022216566996480824561668924274786320642 (-470749857622658113179/125000000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1069949570571550391787650784047441098525332115027667568004213482508294758186312940802774315684200807309225878920150994837074258008291639701520237423918618836623809322177006536905625686557836515433528633214529997004864055736224018560011855609536768 (-117584793248412144267/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2054444394005075789863189266252004227315471231514792028620396935221133070310045651062706883837746153032305970704097312215159337233682606698773951038212946441494517093900875899855539240645747473234337605147542919104217663954441591839702583640600706 (-187683544027283847201/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1398189405326082399620003624609497462559032277374345712339424254006179465387408960037320903697172812280176558955683992059221924141693356409453863363433448584028791967211326980270702565884279932927907724621423332331354693919047956679628107793522949 (-932715735577378089633/250000000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1433847836711682012129283055186209178341956616917828330106704772380340305210111519392033837828083483006298068560676787137087850861416899068689222419484365658282555503146554022304403983109180723714948936149941489798622043568572578541180521290035456 (-1882630083024850004481/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2504760569993164238396975148391997745669906542542688837087921854337425892016321923694289416849399795715742399302849418115983223359840779537122165132941641084139094681537098150461609761436039948746249540609590251626901679108267340305218536491360386 (-15016667127461415357/4000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1507872486375120883923246100305299467288232997520942113072902615074993856146698105429508570783270458669369465175313133590223273971238004816567229454127202217215553335311437206987679079236405296392513459689584175397212590206403999542471362812244229 (-1879685671627904797029/500000000000000000000:ℚ) true))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 false packedTree9_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1550531369178784154691693672272836414728869422079674033477430639824344427680663782036965902430907551594431856953926181886143201615870446166565873836298230037741584737960801957252713796097232998875997647723532312485584790575133459258672185812840706 (-1882138439889517442391/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778883852837079742358751105997320679307489504067091611065736077613982835224841810122002544149380995854091620866660326914381365335899637876178057573843809416708362137365446512506022932012463517674105208023136792431211183596252434504834690290307202 (-470431746975847588131/125000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1673404459996274713574217523642258099967232552273361004449305561848138045242420300252067049498038050353330752426133286935658640170600767489482592379739947011004217031779657636103019872619843887705420337624407598321476303106345552798895172946395400 (-466233801071472680649/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1926105797435653236058167146374152435353155322362513530460871839641510966112365946653638687060537471385322683653238022657692645337976839712214891715803375322205784646902653779898854775831846594342312055139988191155966752559144063107678231149707394 (-187305223612573704801/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1729641764409105284844699618921943514980277588075315611662755998044531506291611124492273141735083748626001747907871245591984424587030373621851986721067030583875765865046065198750897445514921615818169978553756020028310430320982324786140127102296194 (-469075746706982074587/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3104576234259556487380118415290146234676040787014393047153472866675614985764398219972990678591701997205180967347490191295509293883012968105543992063362734644039458336057397580529025472125182219884524877693477130942960243763920054439102239444603008 (-1787874527820864351/500000000000000000:ℚ) true))

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 false packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 165 23 4 :=
  .split 1 false packedTree8_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 165 23 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2352616067927242010360365411898929746121207607262578904567889332934781375890285435059682517967761567813927394884400247755978347054546246437468851778718253522101201690172165547474164557638635570505546325731576332066534592812415095904411483620933899 (-933337928712679620423/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1068470339291637497597886365188265497477283398680114888796595850726338820991584549406845788525446613240911865335087310178853491867344353958430195237976215786808004965872755051516952396526936864340012105220786164465580936310666060130503177205100811 (-375982832725098429747/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2500101841893747781494741147632390220372426684836852375631823717460488368499652946871059584277646889837990071336360958335512245813125282140713655535791155741741109806071104844427436370866613580286783753311844925594216696323227906331747639377662082 (-52969121491927914567/15625000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 165 23 4 :=
  .split 0 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet0=packedTree20_packet0 from rfl]
  exact packedTree20OK_packet0

private theorem numeric310Collision228S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision228S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision228S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_228 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 228).1 (representativePattern 228).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 228 = (![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![true,false,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision228S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]]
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

private def supportWords_packet2 : Array ℕ := #[595241769369032131338173886360611150594231166755562720536087862816149745482908190625576795572079193833462738412260507070040883825286610567973855648420256994355752918348438760422769269777954747413078753955541417634907318590483984338317040950364089959316209079024170118115469755464421163000412407674547899649177944146090665609649759545919627957303040394763472473960246444009228738381334730253123472528742500960540081,
  1088707024697099792813261174712970215221488586447713099507158954602257661976622126811974343426169770822804221844538488947546259544283236104589814278549630583057142575086989959061534274441232491468342638067818209684359253069672402485649261953358848595932292064932090658719366754517992554543362739824511244622098057838328215238103362382374009135251097851716776230595571798739399187253920890015841978913052883823913,
  128970143451307144856414737908692783714698317837600328423809560472042026925692398449522395657499172233759586501927846093963160779723317366152194131813246453763097383193899220744875687683981186416239088229583881963485727471482566398275445956097137969121162310232416732561211778900353792652859185653694719973019851855261074955717959580548383965031027372572186637961924750139876859921191238490423321595817926515977731,
  23319542072272594548885388419023702983848589703912276567296641901433543822924374777953932329086643632083327739105695033021459813723532193851087194532105957252958104084347382724497175916631709933731950173724718982491661287505346876036091450408725859062712147461392949411350229855784697417935620949045928407257330470448694951524245091337831986551257375809145037685348268663523960192709489673559082651874690956580633,
  28122007796034651434401501187111132441989740704418554845122818744547781246024341056682192716524124540595759875743794613196048099409229471010309270379177232822706989781762137178034109094793544441734891118163432497507848048427321458157889895304432786354467408540595116378991028853649553815162517069529348519768595016673841999871597296329023671066183228672171830630885501429223715262345486029773699799159672682004566,
  614803596192786492665283391204440047518466946785094917058165132515097660934814915773082058854579683203000952479323119069970405684502290474119335124643352630450632451795546854293208555710139700199478472965099397793969453610269541590353609943048589080375155961062051443633121586297384938486699767072597966936268167055006598502111369267640970186321190800748780832888699986737997812477473901932993913090581301184281569,
  38262324630681515749767792014728917152008337455123772641140517386579587439336423328143288752803283679897937015156337673405917382862182136604054006487203385670719519219626805769114965096015682334158182669710803978586922926205494679818947217774104279034563738546894218294170187970083553770936594754719780069329699561652161459457657658555306802577059610187800622406890974245607074809767914913163944215464726070615041,
  623839117392488449568537776218400536882624948162645528867987308784865747003293175461873933881420314449127171113024160403800888976448607928094739339480890439457072195084741363175064039280171091446820006735008451358850637031264611403232542988246582931315932945955999242107120704322569484527552075816980926766814634232093972624372208892715601444077791558266941851598330138783768636980129400143921209369522016299789614,
  476785425573292183126440520192248783430868997330779088277259907264473146967308098386724293109170789432845771149863275372582152887425839652270503076667482586488580951912134422741021380284702034634041202431039756538516704318000764797621354229587561750733385612026425512600518986287215372838630397479279758749234659706399336430616823554838430695858428919648842709855128040036130248544486548317037777442996149800972734,
  15724585133599697573803068870103967209494066517097125125053287532544448734296956905343670775153487053643969960690839550677344411983488480594092600294864553440869900382489876810620053792205144503545053465010950384284413364382549225695]

private def model_packet2 : ClippedChartReplay 64 153 19 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 650885831244810821209899323966696393632342090814020558817813183817082243843813951551409760834257982994100027327403434571714893350142702405057085430175513255760236937738729849315540634001533906841367030149321442299849242088954961560982607762456832 (-93669676015353757503/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1401238927958007157421728673916110502906306722406802190123725153755935454046717095137257194190019660305382197175865505041211783125434561001026320802168780157897768613191902338955517358461697601101752785464452291130058374796387897129209780802322691 (-1881107434526621985477/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3172596024363011053328237822105054477779834046066498261811030994417162585071955830926658985263038207995181044489993769347437003420364899293637112628563737543227429881766369090183608736066724546950907221462697978007305842204736565263566090329473154 (-466476541171367855019/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2205109821072672700178376509408991146770164387401379613656371576838435196246150288496089029874571859927985166655574862656391530068477108128051147325348270248964195900648690317303137525710077006527065225007881846420932139977881929547620081467502722 (-1867235399499127803357/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 167656023452851117770320059905448297187080432044911184502718875772272599157826098466117014405516207213599486191360778280425000551580670620613496657995969798684366859991005618074232991495993511250672752061191393478539401076520995181901381707399425 (-1878007810146645209523/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 936080220687092883362351070759295409645998152641886014376619362319444587043295388903498369514010050855139515755324769275345734531890813353398494978061503973656673157949913154017204256739930044497510501616316391163478703207077055110889393230164098 (-185011262750405192127/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2042104868639992094044747967465224003930188588655134066747348711194048616692251187089763010032028665497043403326377288858652495138075433002052143488352106481085054723836355730611771118398348570384297434984603111880534015827898376372110378023395458 (-922544249386643494113/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 488638922656036922189927763370441379095796830209211521340843905772451063201420872456266654952540009804582412216394680647384624054624526954045731388157987862121563447569532475490800742227685245128898191610293768462179587550712799549902986569220354 (-27387036193455789639/7812500000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2973131567170186216442855606042428533623121718084148798826711562254000609803558161716613472675944571708806275467340007806138778795399657963908295581883889316993774708957903091652984467152554581624561358895713072023933382838462493670078206814400642 (-1880284812230787884469/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3241275322768966699591987953750895285185101429917515350708890722314507657305167511767911015163632695290209642634593348944182004086289659835531724617080759119701214112317305896590501068956972135836603707818294301318253860344248382774021659715395713 (-1866597263942339631/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225955194952386370161623250269086989632242678426201983434128487101247398415702271633864720758371633306777039947015036586698973498525168084764275309782393120884670703979008566345237619727466325716491248045386880523484273487318228053408663980847234 (-185777466629379942459/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2908928928813311340438088502838539466511980616622072537524518023707872256584340196381187422116000846120787812355650044340089658672682973368195596930945303303376753418709362692038204532946140295172165565311815655201862537933343418281457040007352450 (-1865894769466216126869/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1485256899595685218409679395648951003381397841449489061914171938497148871191217624633523204440016048229064028971540024126534873963980322666808267038389837251835303551734040464356702941852187853472228676697360765665395585514306190080325513775505538 (-862644882458846242617/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3087610148755309620249837836465991440384891179586846965152333802226984661918779042045129869529186121124496413896883798466666624305668472863515248756718787432535219888791835748966682139839455715858728526115009133801892215563198567383896034016919810 (-93964190705618963337/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3232247742869446192951868877898490220304339171907008598650822429788083259559571178941887993946401607473347140433589200785780554130178426037863385659580618079238016865107941700980535462660802984737147005837821507544550454322845328191554166126969090 (-23267480612546455809/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3237236563730220467252192931885517866340866902080250885441866005851176962406937658064144438844405073390144492167077350491269792121366754044962323554150665507253761219435161955745605520073975165072077994837104965997269920555646368542048231623454850 (-46606784922890277693/12500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 209285531528438316822955283965418941111503957221770649054210546946392130690003376111287803336794359040142356999332023424272136630454835873398712381166358532100861220890453123868898564358617228964524740822347980410394342322546160027129973374353672 (-1879690130636253593013/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3051376575077942119167952052166776604867306036100328177118480837175752280915390079533300078627220380043448344798092820713902278189797332383425918774565776470948316186059256822197799801701753457542856763937099286368984799144531214121714276795682946 (-375434768995568241/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3050830943959426724977597494508011737068369489173481776246189624596910336380455717143865222595352037859560810316015239720325076071930481393741822029083655572186806306794375384664467371107553975887007772122454573716942488766648138002068648482795650 (-938550276656778808233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973847571266847830414259319062991814552698508502697483498919960642030513632339054173089346269040022127187963356968173090679011946915350521652018887000767673154486109225843631905601771119436370168769432017488399607807605347603173907358573863534857 (-1881319485696471214053/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 897574547138653794655490654882306751855970104050770448108398628476047043453404512570094939064027122701514821467680933255463691725227397688394357731835664678552519122423635149551891937241130442886948961199898875701538984737826449376260489596272770 (-934266210067349435037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226166774175973542923758627152697251212402838550160051344622697885032120040722596306084698383936337181347710662564888645699418448573236815566841837475803018860961704475063698115686902750546343569209770498614972074855939198144356991695398302937218 (-186148848352009142847/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2447097196087364622650639945180031797884412504181742056750473551039627078943331186360481024734685412233630799672886692885561359180736234742172423358035220111496424595484394202958610236283622486754915945966795218322011484877681781244063658354593922 (-74528434141136402463/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 952480436607143177226441226784865962134473335106400834142689863024639207649324858555064425811810240629188155580136908909904237203496081448826357039550607449872158495995524356387274397115555662751092999752118004154865879621804532914793591157481602 (-58489944237709235781/15625000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269856438242005946596410748254079867187910778450952284596451114827345585526758000086322442464410186619705842086389595575753243394420537470084176385003167827696890315711266043520377803794930633080698461695934395149725623407626532527938117106499714 (-1883056658280384127677/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217867831134832318621036444961600792433685130227606803080053234625421813221493171847811300601873194748566153775512374713671345483538467360026891017802385267031269974529875436746488881012322102776543494648009453177164216199694196182336599564648578 (-463279315295271265767/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252314402991119747670644236312215130812575449484821058001235556639348585265574779305541299381133694750219817177897424771191678616654475369019865483682620292796152360557879919743346241889722349084783208696123500903422726480270194510014789001175170 (-1872954467336200982523/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264176123446997221367537098341115697690242626152479512806036997293533263443942273988201899669655017605986193669993902110711396384409669907060744727000044310730055135201037897534339837328949648100243416934155539027908344799999271493982094625194114 (-939892737110930895873/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1682919169606435548627472082852556433073625480285583763691967997134895468324173104872960187402357797570366348142273342327187329827149512662549791193146322673594771581810464701416118315735533874108486723733912919593291034747355181145705365500481666 (-923654020462793746251/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3215200703502474391447951676291121657374539617546578431211701500606705973899100895477578456317832099669978124147022284052938633577230780696668054614656506385930103045377956529292857374105829654156909067759270018280881011359784479327205710918250626 (-1851581316967298771313/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1925118931299586936576494529137088133333259418376022489857729167303169267187901764757973029173512005455690110213570917741924448197442597965991004476068136871707792482078063754565504346931589431827749875324472104599663417032346357531179084935213186 (-928004369100231895689/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 989269721565469968874232025369989871597011382261563120295886702434926979162907498314448978923475880065587439034297277654812681109667199355385926970640734966567042371201140257424803019399988711177864830942564180988931234624019218282904015958642818 (-466122146147931637371/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2141393400783838225686754123079322368384873081733188146620183036983890597612894921958723761998600941416469150082156462595526848176053888537131225256296835950961034848638515322258860925645210362345305307005954526485408282429370073036567939137941634 (-1882631537232401817207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269955818634595995910187132375321923650877182622503792792946868350675184415515170483984516880088245160853477914618601987282615206192156855495505791175969791288526321941220731818355917761371201950691104794240561707539482455807094473238022048440450 (-56183881547597674257/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2769530570758222056476869788666780382790668397383402825199162423376613871366834901737831108118663703774281477253862058539503974444122522099128539433258260773794188014415927233893342472792282104106769830862106715801687062461914954418209150928109698 (-49841475359789912283/15625000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 678582783632208924008225535754022589754927329074514948837548573029339520146810318599034150610953999003358948078974556355439563910355874487109848420179485240399462117475382081689554499822011744544826999395509105160824102322315225996043369070731393 (-467566773140582350407/125000000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤153) (j : Fin n) :
    Fin 153 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough153 : ∀ j : Fin 25,((model_packet2.core.support (supportIndex_packet2 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h153 : j.val<153
  · let offset : Fin 25 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet2 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough153 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 650885831244810821209899323966696393632342090814020558817813183817082243843813951551409760834257982994100027327403434571714893350142702405057085430175513255760236937738729849315540634001533906841367030149321442299849242088954961560982607762456832 (-93669676015353757503/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1401238927958007157421728673916110502906306722406802190123725153755935454046717095137257194190019660305382197175865505041211783125434561001026320802168780157897768613191902338955517358461697601101752785464452291130058374796387897129209780802322691 (-1881107434526621985477/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3172596024363011053328237822105054477779834046066498261811030994417162585071955830926658985263038207995181044489993769347437003420364899293637112628563737543227429881766369090183608736066724546950907221462697978007305842204736565263566090329473154 (-466476541171367855019/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2205109821072672700178376509408991146770164387401379613656371576838435196246150288496089029874571859927985166655574862656391530068477108128051147325348270248964195900648690317303137525710077006527065225007881846420932139977881929547620081467502722 (-1867235399499127803357/500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 167656023452851117770320059905448297187080432044911184502718875772272599157826098466117014405516207213599486191360778280425000551580670620613496657995969798684366859991005618074232991495993511250672752061191393478539401076520995181901381707399425 (-1878007810146645209523/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 936080220687092883362351070759295409645998152641886014376619362319444587043295388903498369514010050855139515755324769275345734531890813353398494978061503973656673157949913154017204256739930044497510501616316391163478703207077055110889393230164098 (-185011262750405192127/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2042104868639992094044747967465224003930188588655134066747348711194048616692251187089763010032028665497043403326377288858652495138075433002052143488352106481085054723836355730611771118398348570384297434984603111880534015827898376372110378023395458 (-922544249386643494113/250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 153 19 4 :=
  .split 2 false packedTree0_packet2 packedTree1_packet2

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree1OK_packet2⟩

private def packedTree3_packet2 : ClippedChartTree 153 19 4 :=
  .leaf (decodeClippedLeaf 16 488638922656036922189927763370441379095796830209211521340843905772451063201420872456266654952540009804582412216394680647384624054624526954045731388157987862121563447569532475490800742227685245128898191610293768462179587550712799549902986569220354 (-27387036193455789639/7812500000000000000:ℚ) true)

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet2 : ClippedChartTree 153 19 4 :=
  .split 2 true packedTree2_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 153 19 4 :=
  .split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2973131567170186216442855606042428533623121718084148798826711562254000609803558161716613472675944571708806275467340007806138778795399657963908295581883889316993774708957903091652984467152554581624561358895713072023933382838462493670078206814400642 (-1880284812230787884469/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3241275322768966699591987953750895285185101429917515350708890722314507657305167511767911015163632695290209642634593348944182004086289659835531724617080759119701214112317305896590501068956972135836603707818294301318253860344248382774021659715395713 (-1866597263942339631/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225955194952386370161623250269086989632242678426201983434128487101247398415702271633864720758371633306777039947015036586698973498525168084764275309782393120884670703979008566345237619727466325716491248045386880523484273487318228053408663980847234 (-185777466629379942459/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2908928928813311340438088502838539466511980616622072537524518023707872256584340196381187422116000846120787812355650044340089658672682973368195596930945303303376753418709362692038204532946140295172165565311815655201862537933343418281457040007352450 (-1865894769466216126869/500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 153 19 4 :=
  .leaf (decodeClippedLeaf 16 1485256899595685218409679395648951003381397841449489061914171938497148871191217624633523204440016048229064028971540024126534873963980322666808267038389837251835303551734040464356702941852187853472228676697360765665395585514306190080325513775505538 (-862644882458846242617/250000000000000000000:ℚ) true)

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet2 : ClippedChartTree 153 19 4 :=
  .split 2 true packedTree5_packet2 packedTree6_packet2

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet2,packedTree6OK_packet2⟩

private def packedTree8_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 false packedTree4_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3087610148755309620249837836465991440384891179586846965152333802226984661918779042045129869529186121124496413896883798466666624305668472863515248756718787432535219888791835748966682139839455715858728526115009133801892215563198567383896034016919810 (-93964190705618963337/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3232247742869446192951868877898490220304339171907008598650822429788083259559571178941887993946401607473347140433589200785780554130178426037863385659580618079238016865107941700980535462660802984737147005837821507544550454322845328191554166126969090 (-23267480612546455809/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3237236563730220467252192931885517866340866902080250885441866005851176962406937658064144438844405073390144492167077350491269792121366754044962323554150665507253761219435161955745605520073975165072077994837104965997269920555646368542048231623454850 (-46606784922890277693/12500000000000000000:ℚ) true))

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 209285531528438316822955283965418941111503957221770649054210546946392130690003376111287803336794359040142356999332023424272136630454835873398712381166358532100861220890453123868898564358617228964524740822347980410394342322546160027129973374353672 (-1879690130636253593013/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3051376575077942119167952052166776604867306036100328177118480837175752280915390079533300078627220380043448344798092820713902278189797332383425918774565776470948316186059256822197799801701753457542856763937099286368984799144531214121714276795682946 (-375434768995568241/100000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3050830943959426724977597494508011737068369489173481776246189624596910336380455717143865222595352037859560810316015239720325076071930481393741822029083655572186806306794375384664467371107553975887007772122454573716942488766648138002068648482795650 (-938550276656778808233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2973847571266847830414259319062991814552698508502697483498919960642030513632339054173089346269040022127187963356968173090679011946915350521652018887000767673154486109225843631905601771119436370168769432017488399607807605347603173907358573863534857 (-1881319485696471214053/500000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 897574547138653794655490654882306751855970104050770448108398628476047043453404512570094939064027122701514821467680933255463691725227397688394357731835664678552519122423635149551891937241130442886948961199898875701538984737826449376260489596272770 (-934266210067349435037/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226166774175973542923758627152697251212402838550160051344622697885032120040722596306084698383936337181347710662564888645699418448573236815566841837475803018860961704475063698115686902750546343569209770498614972074855939198144356991695398302937218 (-186148848352009142847/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2447097196087364622650639945180031797884412504181742056750473551039627078943331186360481024734685412233630799672886692885561359180736234742172423358035220111496424595484394202958610236283622486754915945966795218322011484877681781244063658354593922 (-74528434141136402463/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 952480436607143177226441226784865962134473335106400834142689863024639207649324858555064425811810240629188155580136908909904237203496081448826357039550607449872158495995524356387274397115555662751092999752118004154865879621804532914793591157481602 (-58489944237709235781/15625000000000000000:ℚ) true)))

private theorem packedTree11OK_packet2 : packedTree11_packet2.check model_packet2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true packedTree10_packet2 packedTree11_packet2

private theorem packedTree12OK_packet2 : packedTree12_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet2⟩

private def packedTree13_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269856438242005946596410748254079867187910778450952284596451114827345585526758000086322442464410186619705842086389595575753243394420537470084176385003167827696890315711266043520377803794930633080698461695934395149725623407626532527938117106499714 (-1883056658280384127677/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217867831134832318621036444961600792433685130227606803080053234625421813221493171847811300601873194748566153775512374713671345483538467360026891017802385267031269974529875436746488881012322102776543494648009453177164216199694196182336599564648578 (-463279315295271265767/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252314402991119747670644236312215130812575449484821058001235556639348585265574779305541299381133694750219817177897424771191678616654475369019865483682620292796152360557879919743346241889722349084783208696123500903422726480270194510014789001175170 (-1872954467336200982523/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3264176123446997221367537098341115697690242626152479512806036997293533263443942273988201899669655017605986193669993902110711396384409669907060744727000044310730055135201037897534339837328949648100243416934155539027908344799999271493982094625194114 (-939892737110930895873/250000000000000000000:ℚ) true))

private theorem packedTree13OK_packet2 : packedTree13_packet2.check model_packet2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 true packedTree12_packet2 packedTree13_packet2

private theorem packedTree14OK_packet2 : packedTree14_packet2.check model_packet2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet2,packedTree13OK_packet2⟩

private def packedTree15_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 false packedTree9_packet2 packedTree14_packet2

private theorem packedTree15OK_packet2 : packedTree15_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet2,packedTree14OK_packet2⟩

private def packedTree16_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 false packedTree8_packet2 packedTree15_packet2

private theorem packedTree16OK_packet2 : packedTree16_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree15OK_packet2⟩

private def packedTree17_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1682919169606435548627472082852556433073625480285583763691967997134895468324173104872960187402357797570366348142273342327187329827149512662549791193146322673594771581810464701416118315735533874108486723733912919593291034747355181145705365500481666 (-923654020462793746251/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3215200703502474391447951676291121657374539617546578431211701500606705973899100895477578456317832099669978124147022284052938633577230780696668054614656506385930103045377956529292857374105829654156909067759270018280881011359784479327205710918250626 (-1851581316967298771313/500000000000000000000:ℚ) true))

private theorem packedTree17OK_packet2 : packedTree17_packet2.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet2 : ClippedChartTree 153 19 4 :=
  .split 0 true packedTree16_packet2 packedTree17_packet2

private theorem packedTree18OK_packet2 : packedTree18_packet2.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet2,packedTree17OK_packet2⟩

private def packedTree19_packet2 : ClippedChartTree 153 19 4 :=
  .leaf (decodeClippedLeaf 16 1925118931299586936576494529137088133333259418376022489857729167303169267187901764757973029173512005455690110213570917741924448197442597965991004476068136871707792482078063754565504346931589431827749875324472104599663417032346357531179084935213186 (-928004369100231895689/250000000000000000000:ℚ) true)

private theorem packedTree19OK_packet2 : packedTree19_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree20_packet2 : ClippedChartTree 153 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 989269721565469968874232025369989871597011382261563120295886702434926979162907498314448978923475880065587439034297277654812681109667199355385926970640734966567042371201140257424803019399988711177864830942564180988931234624019218282904015958642818 (-466122146147931637371/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2141393400783838225686754123079322368384873081733188146620183036983890597612894921958723761998600941416469150082156462595526848176053888537131225256296835950961034848638515322258860925645210362345305307005954526485408282429370073036567939137941634 (-1882631537232401817207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269955818634595995910187132375321923650877182622503792792946868350675184415515170483984516880088245160853477914618601987282615206192156855495505791175969791288526321941220731818355917761371201950691104794240561707539482455807094473238022048440450 (-56183881547597674257/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2769530570758222056476869788666780382790668397383402825199162423376613871366834901737831108118663703774281477253862058539503974444122522099128539433258260773794188014415927233893342472792282104106769830862106715801687062461914954418209150928109698 (-49841475359789912283/15625000000000000000:ℚ) true)))

private theorem packedTree20OK_packet2 : packedTree20_packet2.check model_packet2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree21_packet1 : ClippedChartTree 153 19 4 :=
  .split 0 false packedTree19_packet2 packedTree20_packet2

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet2,packedTree20OK_packet2⟩

private def packedTree22_packet1 : ClippedChartTree 153 19 4 :=
  .leaf (decodeClippedLeaf 16 678582783632208924008225535754022589754927329074514948837548573029339520146810318599034150610953999003358948078974556355439563910355874487109848420179485240399462117475382081689554499822011744544826999395509105160824102322315225996043369070731393 (-467566773140582350407/125000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 153 19 4 :=
  .split 0 true packedTree21_packet1 packedTree22_packet1

private theorem packedTree23OK : packedTree23.check model_packet2 ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree22OK_packet1⟩

private def packedTree24 : ClippedChartTree 153 19 4 :=
  .split 1 true packedTree18_packet2 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet2,packedTree23OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1:ℚ))=true := by
  rw [show tree_packet2=packedTree24 from rfl]
  exact packedTree24OK

private theorem numeric310Collision61S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Collision61S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision61S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_61 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 61).1 (representativePattern 61).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 61 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision61S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]]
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
      (representativePattern 56).1 (representativePattern 56).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 228).1 (representativePattern 228).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) ∧
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 61).1 (representativePattern 61).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.exclude_collision310_56, @HlawkaSchatten.MiddlePrimal.exclude_collision310_228, @HlawkaSchatten.MiddlePrimal.exclude_collision310_61⟩

#print axioms solution
