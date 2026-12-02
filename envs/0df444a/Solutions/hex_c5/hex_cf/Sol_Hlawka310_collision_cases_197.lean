-- Prove2me | solution 1 for Hlawka310.collision_cases_197
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:00:09.525703+00:00
-- url     : https://prove2.me/submissions/91ba6cfe-5ab5-44ef-867f-0d972fc31d6b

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

private def supportWords : Array ℕ := #[610951448639615685844141877958937983410243675458342868275508930673044898838723223047793521410925663098863788703153234402561020621256009665365089783684088657905840885099220993241992102617591661804457679241368469012870072572849541026168165189844747826652407063994483720237723117216607301987809152979907345810278373897404576399966492823731687845445213404433702924117910239812440824227079960462880979834139163702293156,
  681244328525731339309343133439266909716506932666059930117853059947931220598580766144496543787225974411067006650705143566604205096669574450825663509683109696323555939619457059070359529704491885012785449077111761229775205212932500433829361702459031506848924525512658744574808005029428831571863494956819547190068311350390606096731563459540317366049489938506111935397813183211999651183822655609772570949222531298971084,
  447242259432204547768381782118712396025385549688837949002744641170825898234872152782971064176047514065453474836090547747336873738710120279569066879985694371685210935885355388448997304430513102828837128567080921901936701807963492881994842816861819969602627724750812611333944916348338937706629486013097350482490357261227475523915433348127330276686656667158761267614900134552758195050942280145587723155180108378092527,
  635126793988974486450417000395268450720466284987838062121374883088481082813888139447063565644932702805128987171036521664271912926144680565513889611601451357326843189261153757811454089774593353057169887537484243960392524850800146545263892428526684157902346979569375644135378836536837818553498269540107424395570600167032418116462420523085617042352903567671718211842678621397296204270641765919770668902778389216763832,
  633208375835501913374424110420548400420986069943587989083045778070314643228437850149427201619662698594146980583589785001507370885554719546153948292456131474149458600193247935051200441391827085222505969239690928353226142414505721161389419171096080602462864480637932911748514375710691423811783512483237199104608448166623812350417174252689446250764944393967402074749081449850446342172811701386664654575763174764485119,
  856652918551315883860789741695372256253594151327145477935963911608661751340282570451595625419933282504217595352228885520882219011661701688858850753537884778115337686639518758476800532476869554098588211717292165313515792890480946678542931763846443871078102034219185088622038526065480013586372467914088885301430528248180701689401043361564498382559326757638804052802251170765279738181322924477629234092107872447833181,
  517153705999723766301280552153277908863800052320190503121214722546929018909852215204786663521401023465024513680473414018069340274332248603673903309330599526515836080264119637857838400588268983437808147753816760510480019463529620016202574306280941632461683648298339265748397648982036733741314247559416139635654773402686223941814731114323399335883759824840270710355089824659478654384264031420330843940006759072627170,
  671630417196939278476354988178213220629827761582836382719270935518517475742379081201092549575848499848574251026798181845337978408265700384249547921364529185763157183694501012082563860273709760861786860006774718914652196354266972228150574380964031425598005627412774062919128558543709689665014774567827186755196549282388876518795991850335021103168590951929389484272476910478469698754514353144098762622773052425301085,
  614377337521070797811381868365928862254102201852732349041171785462182278923201045933250612376351047507318578626260561806358685398710148676635658397067401700581128623844787630023395754173982658162982369964150186261077651658995291507112554729256812381894657540496030288592081443272672661829613765531133660827629187883082155411880121436706765543123733722180768514690031900715617994225139898835065868117500081276475373,
  784817031290910418426092849971130207251096053140812812196412695182964132861418659632376202043901812395896449225564470441778642849372903343351490182745423551123157288863179797946801840317221773050548539207402674346322317386406188386423160543974165479258889303494207228323745473594227299323937903743637017115910154361946362063488678584827192567646696149872667541773551452863274411979089064423581000252975524168630804,
  596844641246339580227100254154149821672762472588826555578821887109883593349699376153318997158896441680041350544872558673399357673048374732443961030004281595647445797151081360992802543651159638251156854118031054076119911571502340587737104882814487460771741624484101570473242368150099991695536291335579642314554136986320877003952131924047405610904602924601505731328040152447184103551661943196069634934314403329479969,
  759555110811525918187723399018960291034720858802783584925624852449570881495725062165402006826529975489639476901920263152177402905651993445972155062832896355068725731647997741096100759696819924896220634254389968358292629883215314912965979425155971452535295539476794685549223339104474463167570172078864526184795517185765173805215574215288442745561714332279675332538553046100925804552202720874168364583129551931887098,
  760003458339462381078493432199990239913511905882638242789679977135771568450713022980242533260066792260340075771253243396504381590172495975252049856727897509118072743513841449620352338321686964945849227714386099968329644250108865702739423816719427662921058070480041079790935471539774835734221267337527330891331684670504844170627018484950990384351918169836840502121019332505045625474501745884683895893076948739271777,
  650566656973639853962088589956229798716283598684994025549326151848676962684895094848425636401906015158958146476344965168145666877750021008789294167534471428319647838073194670664911559494535183421955650407770150560383300136712127123097467356074356462832150090595954751771934704629694572239783556160778247280016097140923064240372626914393958028188837537675890051526888916681079793423857001505874634429643145316642170,
  812884344584652016264086012660342791095033789006258176881509432492130767626333962737954229478736806411771132348569469047362734313017061102125721012155602550853564096154415796076557314120749778252276373567171479439394329802941493707935853289575270424032916865961019439439136199286661206499366072993466816052822401205514663043043526469740801924162161278638887011232161354662218289643351933331268542993401224116889276,
  1066701026852560395886789986983854194399957455401344224150604102359344431270254618261600696142070479379934199169227731691394467502057449909407835955779489773689987762628703820694749512981780115885079646167567109865519220306853523856839244250637033417359339247312853871351325295608751173601954866375959462821521561269972530061892420919586958575733839317803447382985765565835527555787119856577269991118714692526875784,
  722536709704092301740343787254045509977526580889251977162212173406308586863817346377040536039713871512326295759259435088959978454774220490822408766391492840653480538252776683322691308589729432642246975564012561025811077220257079576786283584391975031163964160897673509422847265380372751591642663452891521896546817881113470786843871233820079697830305426203174112648905232113108685062786384494819665527762979061914472,
  769441385053496611923977999517632869318882537753283771920156397105095704681284377387754999801946294839008417237587781394241184928396211520906757240890225241492586671329119170737001717700431455719597012238616388335855255210308144212654794550765371222660927513473546375830676348304011819873452402442380326200996220541448916459001515443940141630012359911963754643989669892499056689827280521570480093568020895578630397,
  437489128512231104600989305742347260490974480310645108201542134134432124415824789943394897340220427363693366705421928248011324448141774015932322072504869508585563375087298315802124688134385740920587243649002169734615206275076416397127844902356464889703007970240696718894300071131929807157088434467808117646106648754685858050283570326216783613818925017784729038169498549098791636467751941183256348851356163950617602,
  738988270374078421373032950792523471629046848730711490601656418336540987728448271427091841729538664977023123713348081900233132611531518068548443386756560815107427749513340076436580275285658242141639821100527730546280703999517131113341148044013464517754369935630970402793667930666463369765695149838219680259380790182847369602726444863753801017975111818177902496765866662853105905914160743266271834704717653859377848,
  852417446991942253472782683614104872711357854238730230614963462454753595001581210626218972557751882592412951685031238595019451914147083205187416256777907364628162698346115952854105948181308725947637243036426433848828981261526655831453959892547710350136044040370051128565306222409877268654668899235274897459286164031210575297828246516914165767294046665690453088351906240997407505727266015160950600092881503120959401,
  785876853909582177478935578147875645955667242448748276012882738935384140612491504514880241939048267825776325662647036819970239724454140042386617017530170696751328846619511370715923633648163413967984480694243769932246116586775565241942699966096998228946855451899720978672250175495977939061561646083955029769060260596558942954521216674603329780167481112716536652383701110809078159627768474968850903140645097680522009,
  822411975116456589022160537725893491682100031572598359349844191927412160388524489217714316998583052277314826826068102160304607249325410890297987806963472189776675215240818762877482257232979353054091792005273557906599164693177559432733509628205195305625966317825381462223652270486488755298836690724392977223038966317920871288514058732063150199482526440802839114238211208948373128530743428582653095322779860599263985,
  795983238424868942444370371609780793338385097690647079780594420578875940255730138740101525573155557654721692517497439078398825127739506656202985789001218565259616323039498964618746992233832976334774422980021617489145514535350020379102778382391576691420780319659191790705873562839459221703558417677582894784216241280993391126617556638654177202346002287276630089703076630703540915900921458421813355416284854877443686,
  863809623166411957709946903308086988254039459585931484174851761436198576613315522404138667233343719867434543236770754281314072866626188262661140339709568316506327899793259511454350764069383317383124091607746723815975771665092188913345885947451600164290587212742386628235021155953026405818806072449635266700236794368110284883332262529009604330473414931627123094576480779956815701603995950041977935922847129597816275,
  982622343026974777486176913338633532303566295398511553422440725948023353609715381733209338373403573122447665663956192363683984380200654061751008521292925934077592955499065359417226816795059745300862374411141567092494171563084070989238639866110622737125114986926173877376235286553247333410436636796065863912956254883282505067627950306605181505273092100810370331072265599225744984084114632080610050647800219649239752,
  764904845032821828003598833303590977455407999972752422099100168326438796403692273140298637423684811151356801407605214406132769074161413377672455116291974488539741739562480943929633614446193694795491290050632599362292617469486395075708207214471083094264852232385864120130539979563855764738310575640328445310329734900118698895673330693957785001415706513903523397597994426834533792092451678904609215086602231970242713,
  798708671986930876182063479519925148328431786741197827005368719967308045722942728485151994174604962709458935873095209257707930428493090691410005859378144888801965478580114917972038849440497702919751899180717408983999013422390960430448592522665577372696770026138937562317058206846619113468361413833312370594257745949388505475397295345440136527598844138192792169198214087092793999618528940288435058858286823847863076,
  817319726290636912012586065414603269317237846382254641898736646867473746602599557396944794652970734806201062865685307441190224688910250735581615229382982161933427745430713414533815875664490583433385629950728252726466814354698093563789533434936357331651795261410584542266838478480168194022177126138340439962078298091448053704037605358632506752708222080979482505826448711448739521410973529544765431713479212617886618,
  808118593614910921941938486940797871048069779025280831808559335208081930143306490272479452904633733758266290118788821444632917915250168987118491274025083061415147791934392468248319432517223741237315432297895738294064686137954950097261859918373034957959341882795978495097189267569962283030307868948964170647938122102478191639305783821919880673543413841573388104548480063908463613709207552016118815223818348153999063,
  614652411914206120884210388481173293033313175511785318361349272946444130487859948466388326672393124398453201785804644948942992888626237771161108085000100501036537961299744036486575544381152306246233392208539245922757034008341565849107247714860788675089532727589562266306472055616167040472308378545404450069779398355683243436653755673406463588961493858674709958111711562893922998113000912048186144607793718015799322,
  792850580258172842931289797381573962474878367466947418154683276608330464113659850728363140470597997657015572436772812906486353744180918609282435550101803062566283335721373722438632021559521133644390656619938739528896425187007113019679376637171698830410693870377624548602049953419185986731500188204262893486647291159738918111859023435933959017990073747594431248645066476745370702333103199100879833791231831134122068,
  859110710799191787330710800560212688211779168151637043481206390553185845293242232135141573663167297261611198992791577773729326143984014987262007777665466110332993292709337855836874734370606992586671312215571363913129100209386987747795699716191153787897282291886497991519478726430418457544560469196814941509975185121193058952923769635333207303826451653512910087313299766594961491039400113264989047122952602452715144,
  712074940707376360724061744657964002829317196330379541223400132406922275381647215525789962172436371997639501947858655286307254923246790553070752093756950791827235313435786066876672313710662567845603788841509107410104530458331360878700671602134385620192809692863439587858295087339383509980380004248468944676747350962628902620196016589940643606307806246388313905341512149711563206146696667642895821093036051211222184,
  971831168694207849128491953374311480131578183940658326005720434206589204325789833465685377800394171013134436684232222424306467190077039393010881075062667641110694407102176534695228842383856138050751339804273737739361973968592994053357404823311308562660502927342644205625520687886956099220718579849297604454241914247776562476589755734906184759114506343500626724014866305489008881266206378786392050739576755115854807,
  831130558934158723574527386757416718975094151518476362873623396047328089469558416766802588536260338274845021171376222802026270308933455702645229787656084195474973959781048310889543677218593376060887888175091706350074780811624306750666000663041719811518737257756689196855996786766666549989149748711552192128354397936545800532263615564379036268904972273962246631639155714941092616199941389041116941743641620659640006,
  43020797437610417414607714515048405418794262841035725597235221994925217262768276431538998452121364247695555311201359446053149982564086760520704023652982737472178383654764515511838514156723131686817840627810793511376785797547617731925]

private def model : ClippedChartReplay 64 585 43 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(3/8:ℚ)⟩,⟨(8666130053873/10000000000000:ℚ),(197339628089/625000000000:ℚ),(5385411981/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/8:ℚ),(1/2:ℚ)⟩,⟨(2083880286257/2500000000000:ℚ),(197339628089/625000000000:ℚ),(196369561311/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1801924073631/2500000000000:ℚ),(516526459713/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(742850912067/1250000000000:ℚ),(697224887997/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(822149302917/1250000000000:ℚ),(633786175317/1250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(12130545853503/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(2390379933/50000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(2390379933/50000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 0 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2903606576996235596097635808911401669955188100720196219363597959641984308834747991908466285246672053277601087544521974870442079929253803527911777416873507695413926718036707023403170152868043293697123310362624859459660816064148056856035375486963968 (-1855849537094415145869/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 641227759324343755843786048818988267984601948284867969802353810849201876463759992093790264114552243845564858285040622219169089841190271989571389617791285532955379274546264234645915377399523569205754544965856635732508865037080353359494778353434882 (-234590474528163093213/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2979373323571058204783972901491430184466748943799628045700986103139599914132796437580285636268728596565829354377904289718569249521854131604452965918945296816487094322155941833936137934755020239829458545135594052844495892379622406068331515858911361 (-5824015547566378419/1562500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2942062813468918201431242506082580684076110114452341492129880136685029251005190556445215891946345385315112919397715449033237848822075615711923675904565039395848955785154994681570372562466054319816615531771489025405328369181301496788073294203535491 (-1866194422046125095939/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1059295542135965458277989732452858547326692807633812225147991138605011284495383894363844155870441019361516387121107151238190446475256713325087108776030234160140380278088126884558906449712409495019890761984890379780813500987262018536094456247357702 (-936022973716430543511/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 284864896478924907248592587325310852970304458983390774325167176206316192530378993566643505153090273492801286389861290341001519396887668020603499962385067128696868799661729832271758259922185654757747395360246865290069624159998311000396697596084353 (-46777530947837375997/12500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 882014865694185118552099421450825926049727032965402126284928631544256626350435552206988882620743938426531864668253116383428878272887079276177387275586377895588605371322247263126948580622343882049434440972914210066754013468039571412548211665961223 (-179816661080845075713/50000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3153474451099472679276302262245059716490120805125976865509515414990181095549254567192786598548659705034727394711415324595351599816696297800556611950952307524059152345309980925918383958911166510777776395494325780233858746996480926929646883184681090 (-1816034182314771459/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 332721444439154373376767700157015671752508770936772997694697874839495330100894845385370084856007681796936581181304987660035736263648343091660214457531575648560877236974417640013188130248838656455091735850975417563712024062876561898603412951965826 (-469660163911080288447/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1292616868658669552626600452365421017837186358912671560298959852851357467785526481865268710759395391611463160567624903870472350408185867455007441564776466411694258544112008256296821891732665578750982073641673811295540153045380877504660349130141826 (-112492603683706160331/31250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2092719369882296854080996739952600398976381452121666569826773924013656142618457557650929955811174161657989697256667743570707488622311343869352007166046063097941806281911679499156614333892658291702511876900086472725977222176413781790939314091098375 (-94110975694148566011/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1860664288881625732548127772906508274782051609086990030823634959495198422270004873410827981190957910810732506805584170559215307766007914448889413187633876799133087195418632026222831267589779005702733038871961331014955481043440144854225238269788423 (-877694415121941057/244140625000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 32262520721702691415663125997102430958929531678509817903206307046558819860675747460835604233889513006268978982059171664232944902409118935296546693872151551710246419872968904226445848591683736237625474 (-462160992163433696817/125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3032788781579142816539130697047080926972436791367695872020309609444989698918799901726290941747213972509740241118746707386686788285186947651147324904156038716804004825068999960326881772499940031729681819720059274647267612870185789930779845669912842 (-235109425929700274721/62500000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3201146743067130822576602797458256407638534104121665965905191741755509384115817658853345711255230064316309790593927788515246178869585672024298732241079106655080471252168869984941702648616711524127591761059706347826811966108519496349476158576218243 (-463296965791163472747/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2289793812745698300816815304678207556714612029516449708413079832123926294278806065431977971725572703078716273102490153510969145028209876255263472298734602660448410009178433944909220373514777133467026262513778552630453551067184967588505101093392512 (-1862990696944382271183/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144747762003066252177899370009272866939189364726522141344524422064021059451824173360367126452439964371767084582259300445932225437866001847278439995126976064339517583976500608552041206196758196524568109778021636216371192590903589949502630544314637 (-235117853456700925773/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3131301766341195574940132057067650164305627124598153621596419532444999220663928901498155129472765743916506702197265671087124346432518924721384006282133287703206023419322582261887863758266906532990332866838152361186361457130644812760673990533009678 (-937768307546032372191/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2791818591328641667119507426527127930448509212624032000105629513615642983322318778372801851223183901321517972596089378285872369566662183223308817575387206253496755961851399527522054931606517121962347719755054153448845927926734352922728082090967171 (-1854137627736125491887/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3168305078934657986675141001546201679031235408541762165852499073332616916588257988900062613360185586186853629153287054375850420596816108226092812634658603454719602900871577393579027477191406790540693556632958354204046643809496170866932286145060995 (-456143724371407284591/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 637019747325499974200866233563057858198960422119867352510298613224313560399831092203424444507869582539750697067344914508012957817704538469683936287497415772461514057169512007996127476478975457884845690158948841250140641133544060536069585708679437 (-232544995414116089907/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3204658077792395809146524508817448705116506874583186968011294150121898535487240883396898501330653887559183949430391398867208045885196390350166094872989502757642140487398890733825598401913303263735779244635599673026927363947728988909570704329613443 (-466522909732624539627/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2843618175854801704359451268878093885030729310612011930473488182740471768334706330432394116690973724095798007420366544888619336959121862100978344411681540013791079527287885034091861805863295447694882554480245617930857562657127285728135897747595395 (-28818332343429335283/7812500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1925296831840902582276563559419139444660577715799393945231968528433547524987691190499842189899919165773049502015137926899308993624803969228473847192969093904442849217500753544487920505986587608786382258753357446852243715489612560235551702697328771 (-185176453942962348921/50000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2799643792781871248733301367192948432567930413810547493885260891859703898232339032520007606073629979649628686489484957425380156636643165083997661105407439982564387694032018916772872396787020149616600626869086343316826280951208002207852619882164354 (-1860687817761941907909/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1908168500001098031248100521585686932923485920640363089173797596989376839399863039788416976332155709904407456180005285916003293374388506673858493632321748036616611570578433714787601876550344753406769360362598057711924421227033102921478292216135957 (-466124539609753819281/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1668965776373143933025086730886582990434232293211794266778312311236158371875060730280054544206516449228114798115402957222758475984984166558880110139716351002220108062871340793605559025578325003477800219931691234133417667998723287912435463070757141 (-188299499503694329281/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1916497266778667577985871411818625430225499254788444561529000454410976802684959572300908153829417149188165965806251133166804557658997070150813066305106945133724407331695827170799330898743207311633460035209908059565447257856835889836810425900290326 (-470479456056064643421/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2960139383845554103622246723256762101170145706951946621146979134508306827543457331541737818528879740404200603016702998497985464763191811618660155100110395302229447207661404691892990216418378274752743976223666872787450566879769842131275323968688404 (-941233895855174953017/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2604791543869020921943983285714712840272938127677336827275945088630307489628185773368185898261315974052861554338228832718829631191721389723161797537579055948572363385029510520615210978586607038746856987585952414877449012563615700277341238834176280 (-94044664495078666221/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 13 36873904071301426206260923536693468233622557392258957285131422116380937132769831766372997269954495202664948327450683189345214617145799777439739542285759986916714645693621432077710339625837471322767641 (-1869377520822700869597/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 971564189726320311112940857175044714180224642363254674376367893554999953700267065333878305662164974009697715233962289567848848111998616066434802791027188279940254581307447056272484124139633395557218144027009819866040213113050820180026767419969814 (-469613411410125086961/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243386660979571986040845297329207211324430162104507785088013720164690057120132083970296081330442622182361010108342023115590764967304885359527498535187113280215262147668708778445428461554161606634020489162829426309175355996233799546131694937428098 (-933906581331812493201/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3260034999967933901885675227954555526200429730057216762318982153894171370788662911730733143771050704892049001174099549232101674645841696258977781247672060497366780836751810927409735543827965264363644461730805400832399555479931555952224780572320020 (-938700342337970425527/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225320431234693991544709089620282537713020521386330760979989400848464453718452452196668731992591769242114735709196683333042533685340007846081581499064079677780691502793869610893322714312675844559800682796901125887706997660769695862828639303323777 (-23217614084973080061/6250000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2897788760450479464224338227085940080648065831397563565749821948640819640250096359699714296454209454291163229147654410331846907050854252300329773568876840318890355595274734562620821830701751752737423733562362036494094013519133381908449267682410772 (-469463997913189110639/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2730320379809858263052068173650583234007467592055230815802818044338558322066726495724112399050016901622108065544599638516465075753258981606887155818590874120405346973074905085335445492536377672382072521109076259791028976110060868987191564344692865 (-940358818749650795727/250000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179937690582130758840403163546732499243151294973865524277940932638903936074578663664294996770763296179201290802876269108607816073709795591355797562475798390470861410594649304631262909344061447446475229087563852616540900078805645259753849526358145 (-1831273973639041094763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2901105785067660060427196518536097057819410528053004630706118724921049603412394543290093023617765076861133191268486320430416469429133245109201578371625696325220954475164982151154981942720053391258288571554648006904795111586451703022846628444594435 (-187718040393292486911/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202102352885543006805005825910653578491356724677700484397871862953759310196084208825261183442386679772298947099709148101211555739796952621837583695272307982371767717305824764824007557441269882807348293277192727040119366716152492953063361594949895 (-1844038214291466904317/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2288070365437181037718107682885333554531750814016331218796776241445171641078501725379064369634018509296790440811076457702284347681011188252144379736527183512105839562654213857814972313447217445434404055212233209740681888991154416087433922127757575 (-455233560503854821/125000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2936650391363135679310465066291928230522569855728131834510022000748294415514571648679281219796553329559217533403540941277104366026569893841488173027502886055537434233059818943309542103078142802201900561278082363506328225233257083822707197884932226 (-941372919678394533/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2290730538538860569380894458649957761168433063224181257960200363535785040243899815526983959138428740465884993785811914528829261488415130654327517990584153149769433605102279090997504795821253059640722493338648279020011030206188701561364677376258178 (-909545320149125157/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2412470145043556609813563500702677903901333805665911376774549319146695634006364998832742518196274340034512220329031300920694178231053944261269260957530024362412681601788878013836222118251560962296243951554414769176289937373073675171448779616190724 (-364126490068062957/100000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3165139230707197214908335487714291598407952595679599351590875681497654290168205632187997000294303877318905070904714894512135054236833002653104219642020279952468293602382932284315122605800010842085675067210223663678333515206939921210441126458458241 (-1822751784246627003/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2863423793630200558289332400654586274589642916129346244671398121430601133084349074209496078845398907287136572947336282291525826465885363558344240533041815618859805188102764365548510102955219262929659875340517829548459390754311791644159373280706819 (-468540835825385121/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883646006026065606307202437857164883871683120515266220892899778143184728734202360125940053959433636541418362077281928385502787768460779071464634166535463312747909940848502651270232765687607500616261352944504155449763135258563168335984759198875911 (-7406585537971012119/2000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2975795647311572556467893375490104232750064939655619894457701902560440942368043355943511568578896931170401658776700663546142219993763004014907640621826392358480613610145456597597417477240372345506061672710562519925918307275650903625604960277520647 (-932348697256896932097/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 960855931579605597779042095925821115171170994938063026232056744054198383540334798337595081905012070462188163432300296288361225898970530385414160160918287353925347212879652703920735287489600958376656634474179938924274196845196070251202835172835458 (-116503350458770563/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3220240810771133547200927623650153124362428452614181390965541990371599406169534814011201720258146617715043510956072107745384892109517625047551836279594193536182209997438527122305710786400733809004672424753198333311317903637977624210139608451715202 (-28976310463355573979/7812500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2586280849287101640520671848614308952691338906012573641661018607158418236389905941787052537133351441072685025784129687426891943502861133190623787405846104191377588309158501967343781442615082151353617566439271678175000651729918554266841059628548226 (-925243387866195063/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3206535306183770537484717159257510335949784945655272623487225859327156502096007011180446151385513387802713373732857015994392007163130119724421142958717370693985494804461303388684320321690173657107565177148653491160948701129263058529617909432111234 (-923295534301089898161/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2901332731980760963629297668630503682014844193091472675072670224538834843994800580227288404892379035120005591828424652851138333315887782532751970774698022811006481294717392212044333021677454311556929572576815762342493101317224185507339488410370308 (-462968595429159332577/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095105309541043362118111533655262793461125824965799060823676202671409256998398748260749586444218249427049804711460751064494011164330178113227354574264611429501698145985135911215153248256249811796954679980909475324798862830742197009910000470884612 (-935149787764268615637/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3198968281914364177005280308641007952923474775697491157479999309208645072504788134427087968946675681262508279062948423870185392974887483166232681705503565843371469211726313639091905147012207541672159301254633622602317442649296458740246560435933315 (-1842233359145530929/500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2354262077708771218859362774500237373545197866169448069912415955519709592405795783053624910961319618419291417143011510051698709305233437695672893492653954250192990652809449634613834513814511166653410915844050303218547251093850227941598327834644611 (-187988119928537425503/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2994815689636597979137716987910486500671791921028035709874066302425700821194276518323577307414835542660385903572041727976662794677666008624762172098840759250697908308761275998274683693321669070954633875278657798967909373075015413453519197028200579 (-937081014550684804587/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3223718883565028039627569438967904613428140473538952667744840045321670069136722086373354292109372881828491412280716486699279421246921166594903422390804044516112476230820390088098027587566122625509907175272579597126750857396241071406848414444630147 (-232096874025612927/62500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2843278263400313198938930121149067101858312480766309010881949286722069024180642564925749792094990541203070921589593010997268478557050612353594528488950529447511193647650381624590491855803225033604965499266276574838028225326132446348664663258988675 (-1847451432224226151749/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2698454850477723321876312440936164846928739731284403285815062407929222987079616866369879527839549134614728960247740268651903141651729589226867827971398925230680810891430105780823558234268238128114318431030523933311786843597581808342609004272124035 (-1840916538982406559/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3214074512330465573571208868590676651163587461046868465324359463267302793152186412570826535122159257840716192239822278060692892179702146056151143944728296570716081196304127073330299433341270271852167980633097268134949008926020556567503168752447619 (-74037309896588967267/20000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759606559668379717812224250075841336551837583854244022661322032853687606077911627855661091492687095563010871781854152556969978749929234987878951248151017004830900514053748862216585590810185502501994612363723133081872475978067975548009021039927427 (-375612471165223557/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834199605468359207525865058904058208089470397401852015515058043487402096670812092748057214481463493786091112156235375803960621062000133453851652455789096362732895149129942280948809267016577269873140707984429904178219557770176298345574590908149891 (-935926527684927667317/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2767000814641953101452991392647562492992429834516717353138427171251468616796999401772472554488465430708576310034554079289517577702462033693280547609386514117614017702653833691366911340246575509134045299851459835347014221086720036144651501221556355 (-375216942838767213/100000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3114031426631517060948798008043487836181352144323395064673536898125831681449489877314440756872002596197964806648885840846633206560044980317821497310714401132091627532918054718485185778974809215927586084453508831598103318274128883429526380501663875 (-358663920995495619/100000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2792369379739569926039660543222678646366069014204534601736097872419071889259679660129923034377479859505963202225140475959139013707047620957925891316301605267592304500132868997480703620454634994716456578719837938460811804734008662812130632652529795 (-233082025957027821/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3133038888288686721151153181852964252652125188246714077458846816781623619012708741058438556418622984923841495566248686091002217125293050343583713677186364748103879267100862729541793174027745095980529219716778432312945826210143939044996679717335171 (-92819806689922628367/25000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2604749894825747560617256324877668694244696777070567400511440477349286953701502930642490739988578000427750445559304249225818548596352773094552736053064797404770577330060942898613253333704066507251711537010016506475855397709010668770733898632335491 (-928962082779396093/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249573302073646480716071374641093398779904997977258243506260944683883074045121732998883842427244888605400535772855567069712177071653774843705636949341643727689813540280638462414355938941098926370581651030434455062646584803404688178469099173359747 (-1871375932166533440633/500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2971303723760704532391831023549407184521031880702791994905053185515093735417721597699725007699970414220045666860257092350522771567430290354221586222742627338283035732674342552935176138951699753854499382172698280332470570065938561208214492318421268 (-235346023407161220573/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 980883521304211085774256007759771354632046441603103798396564520386388146901356923230664846950519474838996607443706443447406233127658504749798889006991011948488829910659832711371724948133982726273296792008618033778797183514560167171628196386263320 (-938690542248250753707/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2994159411153586892481963318288938827878030896424604956948455576283620618861942962811758148576988518709159871347771693401456768476095098646023157065405699370073691667498028382691608517905060846343170514661346250077335880948507589832007806961062165 (-938514172011214448013/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1829843866624118243429928508448065615490514020699657056070832101285009496480996303874555189782034019146526308029676415708461562239403084053656013486878857237950311105862714500478175607957761802983015214431175342989819930951563984215425966036996373 (-117434053203134844321/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2538431386092206567391169340394329005304073711283392984287284413454603863836665616556893560008211689125829478448954033691353731616065544927770850292543183022912149204720409536134956792875264570611819518783792883795332150632466922759978950476816661 (-1882819628440882015251/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2307918726226972072276743482500882349110044943141767962676881993068310943862619464146693476850328337169912619346730246632408967048373146422986561493599819079884420984162381914505975051100007282812858765749454306435860622025214479594086606570049813 (-470017734577487662551/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 532897217280992873096949434868244969299034225878645221885123496112540073253731993814896932665952540929344809643282694882079507770806893659493528694444026007756040884486058217438538953344282054878797463809081617218282746383972916167185652534116630 (-188306560491512387589/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3128228332626265643385406387812014754762222079125941822034431577370869064940531272538323532897196842100312014565794960844113965579671618190305388940725666890785281348523757021097967654414224255744542296352359873846444257640572855416231874109219095 (-939388016279159291469/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3106557337813268463506658630553178202702719376808433870023186468620580087109015225486894174032360126121713173385678532104399197943724223482499040998876355222502163636390663334790746392725742116923157975634316482167291773844792733125060202442461464 (-187706588867170834671/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2897552905486846826870910335222342843334748151119874109864131236720746002613910257943429605742648955204886384592046318521077203681699229943243120118034093282974273850580335629038086355942997760615230961343918942836558409171507254807083459194011928 (-117333032405429163123/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1579586460662116701757024668621448149548316553922662430219408309228211628685715533136635676471520065950919250235276835788633526682590476097438678577988547549905284712278783957409750765200000048899575812370476552030216276621395828116341107539493144 (-4706339154770004723/1250000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2093698291704292552419007185216577151349640559337221065709701247983798505270024624053996618094134514948850073036402300170134231258103915082704982059571199771422007244099433809095050306967729512004119282317798921672424124957083365693408656527597857 (-1865451442714326752667/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3173260768098719639472115314529529349082919273379721186305373681693662856863057394638762623011583324801565411989240765414806835700525651281286379007855363349667154133798690778786527176835602184378166433951139491029099798402068735153058762289729815 (-939454046076213677853/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3179766692477631181832215737592472160192108970950600178754016601969189948279966412662558638466275557870479848113344212228096062706197388601936689537231650035732584291606423497478483250987442521741359433882249646799693238289355297083495969912971395 (-457793866724008323/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2549520632704193713449839432334254228101705229431285994906604352178286250651305494779219545249009607967543154197888977948109672311272504642787387572576253594247457305514678676935943635203673171092934463822121046351108897786468861072392440392159512 (-234643958005307846793/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2667924591035772897877602690854721277890049559374361038392430438712364682519668314445993760305437885261564431202661857919776644836213130699128693244283739789314318364989263719936001694176125621805907837769877434061105641182388815010388908386316419 (-468027576706098875469/125000000000000000000:ℚ) true))))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3188358038370426451552303912481142933822618483503150228140979753670417204067362773512788007527333999381288883980848483155287196596912188120507732736473444462056837967117265672560735672183612908715454999033017545832293463084864787547571095819284769 (-918061543092898071/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1814113265215945075003184019300028091432079287660736844166214430974612731402304089566992209225956654727645342377938242380584838596026595108501120196120927513331896461890291407648084875287323973746188850239559127332113510449110996315709930216370457 (-939886955931913526871/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3082505158580586671488102901615708969045983387229084621360385487692131457184158288475497071601866443568401815717883021881710707796454867372976180944769333441461333631396684975792401994685695593156471169774437487117929596203554355330265003185705245 (-940934171442956266047/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 259140921002648975638623707524227656879873225904007388388804880903178745831375992127734705623729559979326205135695752527212431076264514928449317191362009630547666254926253220280890313264167430997104972377719935610174329933751997801982660827840789 (-375272058780790503333/100000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2637650190600752842369129422067865740597265871178335708320326679037487847798541049776325027460036737994699679713215950022529202790328055447298087529123463540686767152960269215677879172063323770754831035827216209774759452137903651074999618518036758 (-2939898661848687447/781250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1362006857587285496723734007889505975323752004383586912866805913654522418153323737524982632163566495052117430934904624587627050696778092030709782947880486992775585541767073786663132759473503338004111897667933812498808025853914860807550220697428263 (-117326303092501652973/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2720901054062404914686298449973377568056079415961096241929610494173602819926526252308355690605373912163987164449608723109613453231648337560467488232313651951901333074774294413584070878846561479659838209059480534247947118073042164242014718672249128 (-469038049008279586149/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2552306742719088345214360516368894259306020335818696890263057908967744217663242149980953792089520360627755120389006655929768534782871594934323677663930048656650371947203749897103534960143607100107852443451867358649197287902796454390413610729550102 (-117399103973044151679/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2672141380850490251049620835262230902790648393935633989717704477709794418741965070950617724882374472270140844434499418881511920772518178499267988746874643546296339620211254496663716018237270914612143287150678171613172153806679677444149524137787668 (-235141824700336426149/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 526360791945436414814975744562405914053937512059611670534905017463465337127368730608598603010384351322723374730031044808370731718403664187219262206888088112720240504041174380598981465603066754078069400160113705387489582069602585034418904148504706 (-1875933884939485879869/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2635183676433871243387591355819795299483736503503763774430228973567535454969658017572324547767305978962893419377089004109209070774664495191036094698223205903062216824450666565836110760790133634538961600946766234988978738087158625302405524303839515 (-117365839366601536827/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1970656885616233708478306996560578038646467270275955597515507011878019925170900449054801209149147961170746935305205928217993110838813678511543410852323588130684303248838087294110156889355741658129563265123354047407993764385661003347254136824447259 (-23528062929840326193/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1044613121340323087058728302230067818248120765886150125589145720179103394735759448816493436287775754336969634417321622318242450158707903107743231284463997879943233831922655813351094322084088015822142833052995833583845866564358411846123869776515352 (-941319807225934571343/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2546503330126384160586895346946526953397286982607551539366894761252298139723281415912192218300164146879643209460336297818279773761365115087179977852263041530014074864398945896703890837217978200514447979502781568202239132737199283416055088951099673 (-58545233384197195617/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1809618528596487971660517412053373499666108560146113710160391419145956427950326552059919005348900718816772446045337485088724873411970335216752418007602515162556711290723191841654813846616124045037388813588617585591816348091555116000847231290892417 (-938074372561029457929/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1228232188298388828406762458503117936194485290540116846111946841237572190544527022738671647645761663102443531777116025048166675098203480192140965352347611928431080731401316579551264054177012410362566677336605434837400097372687869045667601898385537 (-188275437683148851139/50000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1310896448818467104212794851295081684628380404444025470803621560832309061229317546115860809797859734371624904395281157067776300648724159290464522251388257520170202981540035811056904466306617217628596541140876482443111964242026649651493501315457306 (-470690058156670682361/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1490552553308098226581844042108073614312638375246332772603382259241480810257684847611785808206631548992849882385059739066824489117653563211246011875584745494136303374068242936535105914653608696771956072672163956458383342999271669942993056356884763 (-1883011002245800406397/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2621821522495939146679627548220803603765357589132449021709594753284697730909121155527759121762116960229170177099835313945994460141754459526126131062116327527355217017351859791745254110798839665227034173733077854865512419339153437617547904729436291 (-1867661086497444807/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1399198437400751202752698103975899110815585439691075674369813332798142052539986515874372882199200443872760130841009632044419544371491545276750254350311968037263637262271087025789089663765709008554297753446158252522374992984639767206946222899818779 (-94147960631054941467/25000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1746358815202442712191327632833714953995408660286848147242807278206076766115362339709545151982442961445109573836685730555738755102651935762401056862467358177943961641611190829700806749418740191563934991610857206309141389563702702100708192124043545 (-470019541950610693077/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1090829572172446604710444727912273544835948389031673251809427311039660188662522994775109003709297965356985032817805441623552418925965112713663304132038232898008007223342331541602067539229710549111454978991732454583383599978105935432609632568115486 (-117522583946133315261/31250000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1778724575851700293112599333120626260363355621900866152311705768364140969476400718487976810702720490659477176529283069870041570304830299235038180705723915585419830976158933117887231221039217997143514893001060714684420405898676084834280174264418585 (-939630652865425401849/250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2186134918079727054182169630010115223296282704165069037719266808403634866156315994569621313246795255347005763582332455362700753994116136766760601802399099589182291897545450515914706083788496558502352549147613925467218784657086896412902563077484822 (-23405084776445589969/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2500227127633678581758869992041862552108266243064515332846923908957372639494071037129890321497454203530835789526096378687149606096494258439404982886072240657715275786675668324753494214857118855717219962376507669659433430831101583171101909558460699 (-234025669833882464331/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1473727017045569285258240251940887573092419177713196096193129401112334187289562813245160416580333293040630932967988796126616567417962463027832366610737182257776084285933788445391916076758455544579839928037194074838211668664291986568872422174240897 (-931109407973046035133/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1411319376917706908138767357966858364597470282467040538787958959260056450451633185519560134663636715824851887304858571169844798827257707579954391247969903825542746663214504712768967018530638488183150339852650436828960707928288284292436828695081238 (-939787947478285644699/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205226496627698031667837070371357673511161500265882104635249252183365868842645993586578362974835458190800206124356364442295282742919482011414120218269626868655970357797214982732086674427806712098818039148358402986996367456604720456574049113391387 (-469941687829282055409/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1605234613521149559492494983874733324113075591328153747073563153777734800749005021923976677691402587261155620521684462349102739572388582140272915211519915024828430026656630759235510413057525787571393958981342122280522104455194463684277909231419677 (-93537408078892427991/25000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2641325777275289215918272407478567909346336065855775115677565498391769694676395036248707853396198265105221673405946180691863439233294641163399431239195845255291914621902495125404660389820459312784134809744264785987214573970997755234977532056862999 (-940918169611517063457/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 652971044383243740244251849052313709920579930036242130000522189973945592191422146125856706685855151589633819909328574218824611333847065474194404645007782503044872582873844578817592575232791921223900126881365618313158301261781227539105559907041560 (-92687698472959737057/25000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤585) (j : Fin n) :
    Fin 585 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough585 : ∀ j : Fin 9,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h585 : j.val<585
  · let offset : Fin 9 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough585 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2903606576996235596097635808911401669955188100720196219363597959641984308834747991908466285246672053277601087544521974870442079929253803527911777416873507695413926718036707023403170152868043293697123310362624859459660816064148056856035375486963968 (-1855849537094415145869/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 641227759324343755843786048818988267984601948284867969802353810849201876463759992093790264114552243845564858285040622219169089841190271989571389617791285532955379274546264234645915377399523569205754544965856635732508865037080353359494778353434882 (-234590474528163093213/62500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2979373323571058204783972901491430184466748943799628045700986103139599914132796437580285636268728596565829354377904289718569249521854131604452965918945296816487094322155941833936137934755020239829458545135594052844495892379622406068331515858911361 (-5824015547566378419/1562500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2942062813468918201431242506082580684076110114452341492129880136685029251005190556445215891946345385315112919397715449033237848822075615711923675904565039395848955785154994681570372562466054319816615531771489025405328369181301496788073294203535491 (-1866194422046125095939/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1059295542135965458277989732452858547326692807633812225147991138605011284495383894363844155870441019361516387121107151238190446475256713325087108776030234160140380278088126884558906449712409495019890761984890379780813500987262018536094456247357702 (-936022973716430543511/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 284864896478924907248592587325310852970304458983390774325167176206316192530378993566643505153090273492801286389861290341001519396887668020603499962385067128696868799661729832271758259922185654757747395360246865290069624159998311000396697596084353 (-46777530947837375997/12500000000000000000:ℚ) true))))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 882014865694185118552099421450825926049727032965402126284928631544256626350435552206988882620743938426531864668253116383428878272887079276177387275586377895588605371322247263126948580622343882049434440972914210066754013468039571412548211665961223 (-179816661080845075713/50000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 585 43 4 :=
  .split 1 false packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 585 43 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3153474451099472679276302262245059716490120805125976865509515414990181095549254567192786598548659705034727394711415324595351599816696297800556611950952307524059152345309980925918383958911166510777776395494325780233858746996480926929646883184681090 (-1816034182314771459/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 332721444439154373376767700157015671752508770936772997694697874839495330100894845385370084856007681796936581181304987660035736263648343091660214457531575648560877236974417640013188130248838656455091735850975417563712024062876561898603412951965826 (-469660163911080288447/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1292616868658669552626600452365421017837186358912671560298959852851357467785526481865268710759395391611463160567624903870472350408185867455007441564776466411694258544112008256296821891732665578750982073641673811295540153045380877504660349130141826 (-112492603683706160331/31250000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2092719369882296854080996739952600398976381452121666569826773924013656142618457557650929955811174161657989697256667743570707488622311343869352007166046063097941806281911679499156614333892658291702511876900086472725977222176413781790939314091098375 (-94110975694148566011/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1860664288881625732548127772906508274782051609086990030823634959495198422270004873410827981190957910810732506805584170559215307766007914448889413187633876799133087195418632026222831267589779005702733038871961331014955481043440144854225238269788423 (-877694415121941057/244140625000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 32262520721702691415663125997102430958929531678509817903206307046558819860675747460835604233889513006268978982059171664232944902409118935296546693872151551710246419872968904226445848591683736237625474 (-462160992163433696817/125000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 3032788781579142816539130697047080926972436791367695872020309609444989698918799901726290941747213972509740241118746707386686788285186947651147324904156038716804004825068999960326881772499940031729681819720059274647267612870185789930779845669912842 (-235109425929700274721/62500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3201146743067130822576602797458256407638534104121665965905191741755509384115817658853345711255230064316309790593927788515246178869585672024298732241079106655080471252168869984941702648616711524127591761059706347826811966108519496349476158576218243 (-463296965791163472747/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2289793812745698300816815304678207556714612029516449708413079832123926294278806065431977971725572703078716273102490153510969145028209876255263472298734602660448410009178433944909220373514777133467026262513778552630453551067184967588505101093392512 (-1862990696944382271183/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1144747762003066252177899370009272866939189364726522141344524422064021059451824173360367126452439964371767084582259300445932225437866001847278439995126976064339517583976500608552041206196758196524568109778021636216371192590903589949502630544314637 (-235117853456700925773/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3131301766341195574940132057067650164305627124598153621596419532444999220663928901498155129472765743916506702197265671087124346432518924721384006282133287703206023419322582261887863758266906532990332866838152361186361457130644812760673990533009678 (-937768307546032372191/250000000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 585 43 4 :=
  .split 1 false packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2791818591328641667119507426527127930448509212624032000105629513615642983322318778372801851223183901321517972596089378285872369566662183223308817575387206253496755961851399527522054931606517121962347719755054153448845927926734352922728082090967171 (-1854137627736125491887/500000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 585 43 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3168305078934657986675141001546201679031235408541762165852499073332616916588257988900062613360185586186853629153287054375850420596816108226092812634658603454719602900871577393579027477191406790540693556632958354204046643809496170866932286145060995 (-456143724371407284591/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 637019747325499974200866233563057858198960422119867352510298613224313560399831092203424444507869582539750697067344914508012957817704538469683936287497415772461514057169512007996127476478975457884845690158948841250140641133544060536069585708679437 (-232544995414116089907/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3204658077792395809146524508817448705116506874583186968011294150121898535487240883396898501330653887559183949430391398867208045885196390350166094872989502757642140487398890733825598401913303263735779244635599673026927363947728988909570704329613443 (-466522909732624539627/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2843618175854801704359451268878093885030729310612011930473488182740471768334706330432394116690973724095798007420366544888619336959121862100978344411681540013791079527287885034091861805863295447694882554480245617930857562657127285728135897747595395 (-28818332343429335283/7812500000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 1925296831840902582276563559419139444660577715799393945231968528433547524987691190499842189899919165773049502015137926899308993624803969228473847192969093904442849217500753544487920505986587608786382258753357446852243715489612560235551702697328771 (-185176453942962348921/50000000000000000000:ℚ) true)

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2799643792781871248733301367192948432567930413810547493885260891859703898232339032520007606073629979649628686489484957425380156636643165083997661105407439982564387694032018916772872396787020149616600626869086343316826280951208002207852619882164354 (-1860687817761941907909/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1908168500001098031248100521585686932923485920640363089173797596989376839399863039788416976332155709904407456180005285916003293374388506673858493632321748036616611570578433714787601876550344753406769360362598057711924421227033102921478292216135957 (-466124539609753819281/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1668965776373143933025086730886582990434232293211794266778312311236158371875060730280054544206516449228114798115402957222758475984984166558880110139716351002220108062871340793605559025578325003477800219931691234133417667998723287912435463070757141 (-188299499503694329281/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1916497266778667577985871411818625430225499254788444561529000454410976802684959572300908153829417149188165965806251133166804557658997070150813066305106945133724407331695827170799330898743207311633460035209908059565447257856835889836810425900290326 (-470479456056064643421/125000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2960139383845554103622246723256762101170145706951946621146979134508306827543457331541737818528879740404200603016702998497985464763191811618660155100110395302229447207661404691892990216418378274752743976223666872787450566879769842131275323968688404 (-941233895855174953017/250000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2604791543869020921943983285714712840272938127677336827275945088630307489628185773368185898261315974052861554338228832718829631191721389723161797537579055948572363385029510520615210978586607038746856987585952414877449012563615700277341238834176280 (-94044664495078666221/25000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 13 36873904071301426206260923536693468233622557392258957285131422116380937132769831766372997269954495202664948327450683189345214617145799777439739542285759986916714645693621432077710339625837471322767641 (-1869377520822700869597/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 971564189726320311112940857175044714180224642363254674376367893554999953700267065333878305662164974009697715233962289567848848111998616066434802791027188279940254581307447056272484124139633395557218144027009819866040213113050820180026767419969814 (-469613411410125086961/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243386660979571986040845297329207211324430162104507785088013720164690057120132083970296081330442622182361010108342023115590764967304885359527498535187113280215262147668708778445428461554161606634020489162829426309175355996233799546131694937428098 (-933906581331812493201/250000000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3260034999967933901885675227954555526200429730057216762318982153894171370788662911730733143771050704892049001174099549232101674645841696258977781247672060497366780836751810927409735543827965264363644461730805400832399555479931555952224780572320020 (-938700342337970425527/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225320431234693991544709089620282537713020521386330760979989400848464453718452452196668731992591769242114735709196683333042533685340007846081581499064079677780691502793869610893322714312675844559800682796901125887706997660769695862828639303323777 (-23217614084973080061/6250000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2897788760450479464224338227085940080648065831397563565749821948640819640250096359699714296454209454291163229147654410331846907050854252300329773568876840318890355595274734562620821830701751752737423733562362036494094013519133381908449267682410772 (-469463997913189110639/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2730320379809858263052068173650583234007467592055230815802818044338558322066726495724112399050016901622108065544599638516465075753258981606887155818590874120405346973074905085335445492536377672382072521109076259791028976110060868987191564344692865 (-940358818749650795727/250000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree17 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree8 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 585 43 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179937690582130758840403163546732499243151294973865524277940932638903936074578663664294996770763296179201290802876269108607816073709795591355797562475798390470861410594649304631262909344061447446475229087563852616540900078805645259753849526358145 (-1831273973639041094763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2901105785067660060427196518536097057819410528053004630706118724921049603412394543290093023617765076861133191268486320430416469429133245109201578371625696325220954475164982151154981942720053391258288571554648006904795111586451703022846628444594435 (-187718040393292486911/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202102352885543006805005825910653578491356724677700484397871862953759310196084208825261183442386679772298947099709148101211555739796952621837583695272307982371767717305824764824007557441269882807348293277192727040119366716152492953063361594949895 (-1844038214291466904317/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2288070365437181037718107682885333554531750814016331218796776241445171641078501725379064369634018509296790440811076457702284347681011188252144379736527183512105839562654213857814972313447217445434404055212233209740681888991154416087433922127757575 (-455233560503854821/125000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 585 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2936650391363135679310465066291928230522569855728131834510022000748294415514571648679281219796553329559217533403540941277104366026569893841488173027502886055537434233059818943309542103078142802201900561278082363506328225233257083822707197884932226 (-941372919678394533/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2290730538538860569380894458649957761168433063224181257960200363535785040243899815526983959138428740465884993785811914528829261488415130654327517990584153149769433605102279090997504795821253059640722493338648279020011030206188701561364677376258178 (-909545320149125157/250000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2412470145043556609813563500702677903901333805665911376774549319146695634006364998832742518196274340034512220329031300920694178231053944261269260957530024362412681601788878013836222118251560962296243951554414769176289937373073675171448779616190724 (-364126490068062957/100000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3165139230707197214908335487714291598407952595679599351590875681497654290168205632187997000294303877318905070904714894512135054236833002653104219642020279952468293602382932284315122605800010842085675067210223663678333515206939921210441126458458241 (-1822751784246627003/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2863423793630200558289332400654586274589642916129346244671398121430601133084349074209496078845398907287136572947336282291525826465885363558344240533041815618859805188102764365548510102955219262929659875340517829548459390754311791644159373280706819 (-468540835825385121/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883646006026065606307202437857164883871683120515266220892899778143184728734202360125940053959433636541418362077281928385502787768460779071464634166535463312747909940848502651270232765687607500616261352944504155449763135258563168335984759198875911 (-7406585537971012119/2000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2975795647311572556467893375490104232750064939655619894457701902560440942368043355943511568578896931170401658776700663546142219993763004014907640621826392358480613610145456597597417477240372345506061672710562519925918307275650903625604960277520647 (-932348697256896932097/250000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 585 43 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 960855931579605597779042095925821115171170994938063026232056744054198383540334798337595081905012070462188163432300296288361225898970530385414160160918287353925347212879652703920735287489600958376656634474179938924274196845196070251202835172835458 (-116503350458770563/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3220240810771133547200927623650153124362428452614181390965541990371599406169534814011201720258146617715043510956072107745384892109517625047551836279594193536182209997438527122305710786400733809004672424753198333311317903637977624210139608451715202 (-28976310463355573979/7812500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2586280849287101640520671848614308952691338906012573641661018607158418236389905941787052537133351441072685025784129687426891943502861133190623787405846104191377588309158501967343781442615082151353617566439271678175000651729918554266841059628548226 (-925243387866195063/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3206535306183770537484717159257510335949784945655272623487225859327156502096007011180446151385513387802713373732857015994392007163130119724421142958717370693985494804461303388684320321690173657107565177148653491160948701129263058529617909432111234 (-923295534301089898161/250000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2901332731980760963629297668630503682014844193091472675072670224538834843994800580227288404892379035120005591828424652851138333315887782532751970774698022811006481294717392212044333021677454311556929572576815762342493101317224185507339488410370308 (-462968595429159332577/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095105309541043362118111533655262793461125824965799060823676202671409256998398748260749586444218249427049804711460751064494011164330178113227354574264611429501698145985135911215153248256249811796954679980909475324798862830742197009910000470884612 (-935149787764268615637/250000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3198968281914364177005280308641007952923474775697491157479999309208645072504788134427087968946675681262508279062948423870185392974887483166232681705503565843371469211726313639091905147012207541672159301254633622602317442649296458740246560435933315 (-1842233359145530929/500000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2354262077708771218859362774500237373545197866169448069912415955519709592405795783053624910961319618419291417143011510051698709305233437695672893492653954250192990652809449634613834513814511166653410915844050303218547251093850227941598327834644611 (-187988119928537425503/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2994815689636597979137716987910486500671791921028035709874066302425700821194276518323577307414835542660385903572041727976662794677666008624762172098840759250697908308761275998274683693321669070954633875278657798967909373075015413453519197028200579 (-937081014550684804587/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3223718883565028039627569438967904613428140473538952667744840045321670069136722086373354292109372881828491412280716486699279421246921166594903422390804044516112476230820390088098027587566122625509907175272579597126750857396241071406848414444630147 (-232096874025612927/62500000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2843278263400313198938930121149067101858312480766309010881949286722069024180642564925749792094990541203070921589593010997268478557050612353594528488950529447511193647650381624590491855803225033604965499266276574838028225326132446348664663258988675 (-1847451432224226151749/500000000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2698454850477723321876312440936164846928739731284403285815062407929222987079616866369879527839549134614728960247740268651903141651729589226867827971398925230680810891430105780823558234268238128114318431030523933311786843597581808342609004272124035 (-1840916538982406559/500000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3214074512330465573571208868590676651163587461046868465324359463267302793152186412570826535122159257840716192239822278060692892179702146056151143944728296570716081196304127073330299433341270271852167980633097268134949008926020556567503168752447619 (-74037309896588967267/20000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2759606559668379717812224250075841336551837583854244022661322032853687606077911627855661091492687095563010871781854152556969978749929234987878951248151017004830900514053748862216585590810185502501994612363723133081872475978067975548009021039927427 (-375612471165223557/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2834199605468359207525865058904058208089470397401852015515058043487402096670812092748057214481463493786091112156235375803960621062000133453851652455789096362732895149129942280948809267016577269873140707984429904178219557770176298345574590908149891 (-935926527684927667317/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2767000814641953101452991392647562492992429834516717353138427171251468616796999401772472554488465430708576310034554079289517577702462033693280547609386514117614017702653833691366911340246575509134045299851459835347014221086720036144651501221556355 (-375216942838767213/100000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3114031426631517060948798008043487836181352144323395064673536898125831681449489877314440756872002596197964806648885840846633206560044980317821497310714401132091627532918054718485185778974809215927586084453508831598103318274128883429526380501663875 (-358663920995495619/100000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2792369379739569926039660543222678646366069014204534601736097872419071889259679660129923034377479859505963202225140475959139013707047620957925891316301605267592304500132868997480703620454634994716456578719837938460811804734008662812130632652529795 (-233082025957027821/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3133038888288686721151153181852964252652125188246714077458846816781623619012708741058438556418622984923841495566248686091002217125293050343583713677186364748103879267100862729541793174027745095980529219716778432312945826210143939044996679717335171 (-92819806689922628367/25000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 585 43 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2604749894825747560617256324877668694244696777070567400511440477349286953701502930642490739988578000427750445559304249225818548596352773094552736053064797404770577330060942898613253333704066507251711537010016506475855397709010668770733898632335491 (-928962082779396093/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249573302073646480716071374641093398779904997977258243506260944683883074045121732998883842427244888605400535772855567069712177071653774843705636949341643727689813540280638462414355938941098926370581651030434455062646584803404688178469099173359747 (-1871375932166533440633/500000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree46 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2971303723760704532391831023549407184521031880702791994905053185515093735417721597699725007699970414220045666860257092350522771567430290354221586222742627338283035732674342552935176138951699753854499382172698280332470570065938561208214492318421268 (-235346023407161220573/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 980883521304211085774256007759771354632046441603103798396564520386388146901356923230664846950519474838996607443706443447406233127658504749798889006991011948488829910659832711371724948133982726273296792008618033778797183514560167171628196386263320 (-938690542248250753707/250000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 585 43 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2994159411153586892481963318288938827878030896424604956948455576283620618861942962811758148576988518709159871347771693401456768476095098646023157065405699370073691667498028382691608517905060846343170514661346250077335880948507589832007806961062165 (-938514172011214448013/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1829843866624118243429928508448065615490514020699657056070832101285009496480996303874555189782034019146526308029676415708461562239403084053656013486878857237950311105862714500478175607957761802983015214431175342989819930951563984215425966036996373 (-117434053203134844321/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2538431386092206567391169340394329005304073711283392984287284413454603863836665616556893560008211689125829478448954033691353731616065544927770850292543183022912149204720409536134956792875264570611819518783792883795332150632466922759978950476816661 (-1882819628440882015251/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2307918726226972072276743482500882349110044943141767962676881993068310943862619464146693476850328337169912619346730246632408967048373146422986561493599819079884420984162381914505975051100007282812858765749454306435860622025214479594086606570049813 (-470017734577487662551/125000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 532897217280992873096949434868244969299034225878645221885123496112540073253731993814896932665952540929344809643282694882079507770806893659493528694444026007756040884486058217438538953344282054878797463809081617218282746383972916167185652534116630 (-188306560491512387589/50000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 3128228332626265643385406387812014754762222079125941822034431577370869064940531272538323532897196842100312014565794960844113965579671618190305388940725666890785281348523757021097967654414224255744542296352359873846444257640572855416231874109219095 (-939388016279159291469/250000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 585 43 4 :=
  .split 1 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3106557337813268463506658630553178202702719376808433870023186468620580087109015225486894174032360126121713173385678532104399197943724223482499040998876355222502163636390663334790746392725742116923157975634316482167291773844792733125060202442461464 (-187706588867170834671/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2897552905486846826870910335222342843334748151119874109864131236720746002613910257943429605742648955204886384592046318521077203681699229943243120118034093282974273850580335629038086355942997760615230961343918942836558409171507254807083459194011928 (-117333032405429163123/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1579586460662116701757024668621448149548316553922662430219408309228211628685715533136635676471520065950919250235276835788633526682590476097438678577988547549905284712278783957409750765200000048899575812370476552030216276621395828116341107539493144 (-4706339154770004723/1250000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree53 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2093698291704292552419007185216577151349640559337221065709701247983798505270024624053996618094134514948850073036402300170134231258103915082704982059571199771422007244099433809095050306967729512004119282317798921672424124957083365693408656527597857 (-1865451442714326752667/500000000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3173260768098719639472115314529529349082919273379721186305373681693662856863057394638762623011583324801565411989240765414806835700525651281286379007855363349667154133798690778786527176835602184378166433951139491029099798402068735153058762289729815 (-939454046076213677853/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3179766692477631181832215737592472160192108970950600178754016601969189948279966412662558638466275557870479848113344212228096062706197388601936689537231650035732584291606423497478483250987442521741359433882249646799693238289355297083495969912971395 (-457793866724008323/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2549520632704193713449839432334254228101705229431285994906604352178286250651305494779219545249009607967543154197888977948109672311272504642787387572576253594247457305514678676935943635203673171092934463822121046351108897786468861072392440392159512 (-234643958005307846793/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2667924591035772897877602690854721277890049559374361038392430438712364682519668314445993760305437885261564431202661857919776644836213130699128693244283739789314318364989263719936001694176125621805907837769877434061105641182388815010388908386316419 (-468027576706098875469/125000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree61 packedTree64

private theorem packedTree65OK : packedTree65.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 585 43 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3188358038370426451552303912481142933822618483503150228140979753670417204067362773512788007527333999381288883980848483155287196596912188120507732736473444462056837967117265672560735672183612908715454999033017545832293463084864787547571095819284769 (-918061543092898071/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1814113265215945075003184019300028091432079287660736844166214430974612731402304089566992209225956654727645342377938242380584838596026595108501120196120927513331896461890291407648084875287323973746188850239559127332113510449110996315709930216370457 (-939886955931913526871/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3082505158580586671488102901615708969045983387229084621360385487692131457184158288475497071601866443568401815717883021881710707796454867372976180944769333441461333631396684975792401994685695593156471169774437487117929596203554355330265003185705245 (-940934171442956266047/250000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 259140921002648975638623707524227656879873225904007388388804880903178745831375992127734705623729559979326205135695752527212431076264514928449317191362009630547666254926253220280890313264167430997104972377719935610174329933751997801982660827840789 (-375272058780790503333/100000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 585 43 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2637650190600752842369129422067865740597265871178335708320326679037487847798541049776325027460036737994699679713215950022529202790328055447298087529123463540686767152960269215677879172063323770754831035827216209774759452137903651074999618518036758 (-2939898661848687447/781250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1362006857587285496723734007889505975323752004383586912866805913654522418153323737524982632163566495052117430934904624587627050696778092030709782947880486992775585541767073786663132759473503338004111897667933812498808025853914860807550220697428263 (-117326303092501652973/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2720901054062404914686298449973377568056079415961096241929610494173602819926526252308355690605373912163987164449608723109613453231648337560467488232313651951901333074774294413584070878846561479659838209059480534247947118073042164242014718672249128 (-469038049008279586149/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2552306742719088345214360516368894259306020335818696890263057908967744217663242149980953792089520360627755120389006655929768534782871594934323677663930048656650371947203749897103534960143607100107852443451867358649197287902796454390413610729550102 (-117399103973044151679/31250000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 2672141380850490251049620835262230902790648393935633989717704477709794418741965070950617724882374472270140844434499418881511920772518178499267988746874643546296339620211254496663716018237270914612143287150678171613172153806679677444149524137787668 (-235141824700336426149/62500000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 585 43 4 :=
  .split 1 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 526360791945436414814975744562405914053937512059611670534905017463465337127368730608598603010384351322723374730031044808370731718403664187219262206888088112720240504041174380598981465603066754078069400160113705387489582069602585034418904148504706 (-1875933884939485879869/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2635183676433871243387591355819795299483736503503763774430228973567535454969658017572324547767305978962893419377089004109209070774664495191036094698223205903062216824450666565836110760790133634538961600946766234988978738087158625302405524303839515 (-117365839366601536827/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1970656885616233708478306996560578038646467270275955597515507011878019925170900449054801209149147961170746935305205928217993110838813678511543410852323588130684303248838087294110156889355741658129563265123354047407993764385661003347254136824447259 (-23528062929840326193/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1044613121340323087058728302230067818248120765886150125589145720179103394735759448816493436287775754336969634417321622318242450158707903107743231284463997879943233831922655813351094322084088015822142833052995833583845866564358411846123869776515352 (-941319807225934571343/250000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2546503330126384160586895346946526953397286982607551539366894761252298139723281415912192218300164146879643209460336297818279773761365115087179977852263041530014074864398945896703890837217978200514447979502781568202239132737199283416055088951099673 (-58545233384197195617/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1809618528596487971660517412053373499666108560146113710160391419145956427950326552059919005348900718816772446045337485088724873411970335216752418007602515162556711290723191841654813846616124045037388813588617585591816348091555116000847231290892417 (-938074372561029457929/250000000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 1228232188298388828406762458503117936194485290540116846111946841237572190544527022738671647645761663102443531777116025048166675098203480192140965352347611928431080731401316579551264054177012410362566677336605434837400097372687869045667601898385537 (-188275437683148851139/50000000000000000000:ℚ) true)

private theorem packedTree77OK : packedTree77.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1310896448818467104212794851295081684628380404444025470803621560832309061229317546115860809797859734371624904395281157067776300648724159290464522251388257520170202981540035811056904466306617217628596541140876482443111964242026649651493501315457306 (-470690058156670682361/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1490552553308098226581844042108073614312638375246332772603382259241480810257684847611785808206631548992849882385059739066824489117653563211246011875584745494136303374068242936535105914653608696771956072672163956458383342999271669942993056356884763 (-1883011002245800406397/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2621821522495939146679627548220803603765357589132449021709594753284697730909121155527759121762116960229170177099835313945994460141754459526126131062116327527355217017351859791745254110798839665227034173733077854865512419339153437617547904729436291 (-1867661086497444807/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1399198437400751202752698103975899110815585439691075674369813332798142052539986515874372882199200443872760130841009632044419544371491545276750254350311968037263637262271087025789089663765709008554297753446158252522374992984639767206946222899818779 (-94147960631054941467/25000000000000000000:ℚ) true)))

private theorem packedTree78OK : packedTree78.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 585 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1746358815202442712191327632833714953995408660286848147242807278206076766115362339709545151982442961445109573836685730555738755102651935762401056862467358177943961641611190829700806749418740191563934991610857206309141389563702702100708192124043545 (-470019541950610693077/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1090829572172446604710444727912273544835948389031673251809427311039660188662522994775109003709297965356985032817805441623552418925965112713663304132038232898008007223342331541602067539229710549111454978991732454583383599978105935432609632568115486 (-117522583946133315261/31250000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree76 packedTree81

private theorem packedTree82OK : packedTree82.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 585 43 4 :=
  .leaf (decodeClippedLeaf 16 1778724575851700293112599333120626260363355621900866152311705768364140969476400718487976810702720490659477176529283069870041570304830299235038180705723915585419830976158933117887231221039217997143514893001060714684420405898676084834280174264418585 (-939630652865425401849/250000000000000000000:ℚ) true)

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2186134918079727054182169630010115223296282704165069037719266808403634866156315994569621313246795255347005763582332455362700753994116136766760601802399099589182291897545450515914706083788496558502352549147613925467218784657086896412902563077484822 (-23405084776445589969/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2500227127633678581758869992041862552108266243064515332846923908957372639494071037129890321497454203530835789526096378687149606096494258439404982886072240657715275786675668324753494214857118855717219962376507669659433430831101583171101909558460699 (-234025669833882464331/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1473727017045569285258240251940887573092419177713196096193129401112334187289562813245160416580333293040630932967988796126616567417962463027832366610737182257776084285933788445391916076758455544579839928037194074838211668664291986568872422174240897 (-931109407973046035133/250000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 585 43 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1411319376917706908138767357966858364597470282467040538787958959260056450451633185519560134663636715824851887304858571169844798827257707579954391247969903825542746663214504712768967018530638488183150339852650436828960707928288284292436828695081238 (-939787947478285644699/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1205226496627698031667837070371357673511161500265882104635249252183365868842645993586578362974835458190800206124356364442295282742919482011414120218269626868655970357797214982732086674427806712098818039148358402986996367456604720456574049113391387 (-469941687829282055409/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1605234613521149559492494983874733324113075591328153747073563153777734800749005021923976677691402587261155620521684462349102739572388582140272915211519915024828430026656630759235510413057525787571393958981342122280522104455194463684277909231419677 (-93537408078892427991/25000000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 585 43 4 :=
  .split 2 false packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 585 43 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2641325777275289215918272407478567909346336065855775115677565498391769694676395036248707853396198265105221673405946180691863439233294641163399431239195845255291914621902495125404660389820459312784134809744264785987214573970997755234977532056862999 (-940918169611517063457/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 652971044383243740244251849052313709920579930036242130000522189973945592191422146125856706685855151589633819909328574218824611333847065474194404645007782503044872582873844578817592575232791921223900126881365618313158301261781227539105559907041560 (-92687698472959737057/25000000000000000000:ℚ) true))

private theorem packedTree88OK : packedTree88.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree87 packedTree88

private theorem packedTree89OK : packedTree89.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 585 43 4 :=
  .split 2 true packedTree82 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 585 43 4 :=
  .split 1 true packedTree67 packedTree90

private theorem packedTree91OK : packedTree91.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 585 43 4 :=
  .split 0 true packedTree52 packedTree91

private theorem packedTree92OK : packedTree92.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 585 43 4 :=
  .split 0 false packedTree41 packedTree92

private theorem packedTree93OK : packedTree93.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 585 43 4 :=
  .split 1 false packedTree30 packedTree93

private theorem packedTree94OK : packedTree94.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree93OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree94 from rfl]
  exact packedTree94OK

private theorem numeric310Collision197S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision197S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision197S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

private theorem exclude_collision310_197 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 197).1 (representativePattern 197).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 197 = (![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![false,true,true]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision197S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,true]]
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
      (representativePattern 197).1 (representativePattern 197).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_197

#print axioms solution
