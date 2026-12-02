-- Prove2me | solution 1 for Hlawka310.positive_310_box_0_off10_min_middle
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:46:11.102151+00:00
-- url     : https://prove2.me/submissions/d2385ef8-beef-42f2-bac0-dc895c73de61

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

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate





private theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1



end HlawkaSchatten.Threshold
end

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

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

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

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
private theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
private theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))


/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
private theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
private theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
private theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

private theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm



private theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

private theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

private theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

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

private theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

private theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]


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
private theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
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


private theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]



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

@[simp] private theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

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

@[simp] private theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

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




private theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide




private theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]


private theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false








private theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k



private theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]


private theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]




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
set_option maxHeartbeats 1000000

private theorem affine_norm_segment {a l u x α β γ δ c b b' : ℝ} (ha : 1≤a)
    (hL : l≤x) (hU : x≤u)
    (hl : lpNorm a ![1,α*l+β,γ*l+δ]≤c+b*(α*l+β)+b'*(γ*l+δ))
    (hu : lpNorm a ![1,α*u+β,γ*u+δ]≤c+b*(α*u+β)+b'*(γ*u+δ)) :
    lpNorm a ![1,α*x+β,γ*x+δ]≤c+b*(α*x+β)+b'*(γ*x+δ) := by
  rcases eq_or_lt_of_le (hL.trans hU) with h | h
  · have hx : x=l := le_antisymm (by simpa only [←h] using hU) hL
    simpa only [hx] using hl
  let t := (x-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hU _)
  have hx : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  have eqV : (1-t) • ![1,α*l+β,γ*l+δ]+t • ![1,α*u+β,γ*u+δ]=
      ![1,α*x+β,γ*x+δ] := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>
      first | (rw [←hx]; ring) | ring
  have H := (convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha).2 (Set.mem_univ ![1,α*l+β,γ*l+δ])
    (Set.mem_univ ![1,α*u+β,γ*u+δ]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [eqV] at H
  calc
    _ ≤ _ := H
    _ ≤ (1-t)*(c+b*(α*l+β)+b'*(γ*l+δ))+t*(c+b*(α*u+β)+b'*(γ*u+δ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left hu ht₀)
    _ = _ := by rw [←hx]; ring


/-- A norm cap on a rectangle intersected with the ordered half-plane `y ≤ x`. -/
private theorem lpNorm_affine_clipped_rectangle {p a l u l' u' c b b' x y : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    (hxL : l≤x) (hxU : x≤u) (hyL : l'≤y) (hyU : y≤u') (ho : y≤x) :
    lpNorm p ![1,x,y]≤c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hx : max l l'≤x := max_le hxL (hyL.trans ho)
  have lower : BelowPairCap a c b b' x l' := by
    simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
      affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=l') ha hx hxU
        (by simpa [BelowPairCap] using hLower.1) (by simpa [BelowPairCap] using hLower.2)
  have upper : BelowPairCap a c b b' x (min x u') := by
    rcases le_total x u' with h | h
    · rw [min_eq_left h]
      have hx' := le_min hxU h
      have H := hDiagonal (hx.trans hx')
      simpa only [BelowPairCap,one_mul,add_zero] using
        affine_norm_segment (α:=1) (β:=0) (γ:=1) (δ:=0) ha hx hx'
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
    · rw [min_eq_right h]
      have hx' := max_le hxL h
      have H := hUpper (hx'.trans hxU)
      simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
        affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=u') ha hx' hxU
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
  simpa only [one_mul,add_zero,zero_mul,zero_add] using
    affine_norm_segment (α:=0) (β:=x) (γ:=1) (δ:=0) ha hyL (le_min ho hyU)
      (by simpa [BelowPairCap] using lower) (by simpa [BelowPairCap] using upper)

/-- The clipped-box cap rescales from pair-coordinate ratios to a physical chart row. -/
private theorem chart_clipped_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hx : OrderedChart p k A d X o s) (i : Fin 3) (hm : 0<signedPair X s i (o i 0))
    (hZ : l*signedPair X s i (o i 0)≤signedPair X s i (o i 1))
    (hZZ : signedPair X s i (o i 1)≤u*signedPair X s i (o i 0))
    (hW : l'*signedPair X s i (o i 0)≤signedPair X s i (o i 2))
    (hWW : signedPair X s i (o i 2)≤u'*signedPair X s i (o i 0)) :
    lpNorm p (pair X i)≤c*signedPair X s i (o i 0)+b*signedPair X s i (o i 1)+
      b'*signedPair X s i (o i 2) := by
  let M := signedPair X s i (o i 0)
  let U := signedPair X s i (o i 1)
  let V := signedPair X s i (o i 2)
  have hM : 0<M := hm
  have ho : V/M≤U/M := div_le_div_of_nonneg_right (hx.ordered i).2.1 hM.le
  have h := lpNorm_affine_clipped_rectangle ha hap hLower hDiagonal hUpper
    ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
    ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW) ho
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i)≤c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V]≤c*M+b*U+b'*V
  rw [← hs,lpNorm_smul (by linarith only [ha,hap] : 0<p),abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2



private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2




private theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000



private theorem ClippedCapPowers.at_vertex {v : VertexPowerData} {C : RectangleCap} {a x y : ℚ}
    (h : v.Valid a x y (C.value x y)) :
    BelowPairCap a C.affine.constant C.affine.middle C.affine.small x y := by
  have hv := VertexPowerData.sound h
  unfold RectangleCap.value at hv
  push_cast at hv
  exact hv

private theorem clipped_cap_row_sound {data : Fin 6 → VertexPowerData} {C : RectangleCap} {a : ℚ}
    {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {R : RatioRanges} (hData : ClippedCapPowers.Valid data C a) (ha : (1:ℝ)≤a) (hap : (a:ℝ)≤p)
    (hX : OrderedChart p k A d X o s) (hR : R.Contains X o s) (i : Fin 3)
    (hDomain : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have qi := hR i
  rw [hDomain] at qi
  have hLower := And.intro (ClippedCapPowers.at_vertex hData.1) (ClippedCapPowers.at_vertex hData.2.1)
  have hDiag (h : max C.domain.loM C.domain.loS≤min C.domain.hiM C.domain.hiS) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.1 h).1) (ClippedCapPowers.at_vertex (hData.2.2.1 h).2)
  have hUpper (h : max C.domain.loM C.domain.hiS≤C.domain.hiM) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.2 h).1) (ClippedCapPowers.at_vertex (hData.2.2.2 h).2)
  exact capRow_sound C.affine i (chart_clipped_rectangle_cap ha hap
    (by simpa only [Rat.cast_max] using hLower)
    (fun h => by simpa only [Rat.cast_max,Rat.cast_min] using hDiag (by exact_mod_cast h))
    (fun h => by simpa only [Rat.cast_max] using hUpper (by exact_mod_cast h))
    hX i hm qi.1 qi.2.1 qi.2.2.1 qi.2.2.2)





















end HlawkaSchatten.MiddlePrimal
end

section

set_option autoImplicit false

open HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

private theorem checked0 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked1 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked2 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked3 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked4 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked5 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked6 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked7 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked8 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked9 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988932811019/2000000000000:ℚ),(11931621047/312500000000:ℚ),(63366479/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked10 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked11 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4970579787757/5000000000000:ℚ),(11931621047/312500000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked12 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked13 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked14 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(28774701/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked15 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


end HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

end

section

set_option autoImplicit false

open HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

private theorem checked16 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(998565670011/1000000000000:ℚ),(2310540787/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked17 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4993026094231/5000000000000:ℚ),(1155284671/78125000000:ℚ),(127703899/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked18 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9973691385787/10000000000000:ℚ),(7093299219/312500000000:ℚ),(14373073/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked19 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1152111/6250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked20 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4993924621139/5000000000000:ℚ),(254559127/19531250000:ℚ),(226633097/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked21 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9973301322921/10000000000000:ℚ),(7092522609/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked22 : ClippedCapPowers.Valid ![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9982916220689/10000000000000:ℚ),(1292304279/78125000000:ℚ),(90613581/62500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked23 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4986648249579/5000000000000:ℚ),(3546605859/156250000000:ℚ),(226408213/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked24 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(849756449/312500000000:ℚ),(14401209/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked25 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1250127821459/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked26 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2495980740561/2500000000000:ℚ),(2310315903/156250000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked27 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9971566129181/10000000000000:ℚ),(7092522609/312500000000:ℚ),(1319724187/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked28 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(997484749891/1000000000000:ℚ),(1463729513/78125000000:ℚ),(2700474113/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked29 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124720501633/125000000000:ℚ),(2925764263/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked30 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked31 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


end HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

end

section

set_option autoImplicit false

open HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

private theorem checked32 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4990356219911/5000000000000:ℚ),(2928573323/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked33 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(57404791/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked34 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9960058431807/10000000000000:ℚ),(1162458891/39062500000:ℚ),(452127317/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked35 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(28356423/19531250000:ℚ),(-169246191/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked36 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(2490053398733/2500000000000:ℚ),(1162458891/39062500000:ℚ),(9280131/9765625000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked37 : ClippedCapPowers.Valid ![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩] ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4991535853289/5000000000000:ℚ),(1292304279/78125000000:ℚ),(4649719/4882812500:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked38 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9959749882589/10000000000000:ℚ),(2324843739/78125000000:ℚ),(303645221/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked39 : ClippedCapPowers.Valid ![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(9/64:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247825749031/1250000000000:ℚ),(516905193/31250000000:ℚ),(304276897/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked40 : ClippedCapPowers.Valid ![⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(13/64:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9949265867449/10000000000000:ℚ),(5480067507/156250000000:ℚ),(1764361/1220703125:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked41 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked42 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(0:ℚ),(1/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(10000115210387/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked43 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked44 : ClippedCapPowers.Valid ![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(9/64:ℚ),(19/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9983917393399/10000000000000:ℚ),(1219407363/78125000000:ℚ),(304276897/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked45 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(25/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1992426740521/2000000000000:ℚ),(445103581/15625000000:ℚ),(303645221/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked46 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩] ⟨⟨(1/32:ℚ),(3/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999519221887/10000000000000:ℚ),(148999511/156250000000:ℚ),(148994739/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked47 : ClippedCapPowers.Valid ![⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(19/128:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4990574559479/5000000000000:ℚ),(682559301/39062500000:ℚ),(304197197/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


end HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

end

section

set_option autoImplicit false

open HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

private theorem checked48 : ClippedCapPowers.Valid ![⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(25/128:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9957167845887/10000000000000:ℚ),(2424169573/78125000000:ℚ),(303500227/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked49 : ClippedCapPowers.Valid ![⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/64:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499646275883/2500000000000:ℚ),(57546537/19531250000:ℚ),(148994739/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked50 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9955077040149/10000000000000:ℚ),(10129903071/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked51 : ClippedCapPowers.Valid ![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩] ⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999920779433/2000000000000:ℚ),(226854193/156250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked52 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(1247111646243/1250000000000:ℚ),(160123937/7812500000:ℚ),(29741683/31250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked53 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(11/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247053499197/1250000000000:ℚ),(1601188249/78125000000:ℚ),(304108011/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked54 : ClippedCapPowers.Valid ![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2494184442587/2500000000000:ℚ),(160123937/7812500000:ℚ),(226408213/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked55 : ClippedCapPowers.Valid ![⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(11/64:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9969167285043/10000000000000:ℚ),(1945366489/78125000000:ℚ),(452505113/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked56 : ClippedCapPowers.Valid ![⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(7/32:ℚ),(1/4:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4964918909411/5000000000000:ℚ),(13735646327/312500000000:ℚ),(112786463/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked57 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked58 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(7/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9953351750869/10000000000000:ℚ),(5064460803/156250000000:ℚ),(10294659/2441406250:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked59 : ClippedCapPowers.Valid ![⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩] ⟨⟨(7/32:ℚ),(1/4:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9928119678027/10000000000000:ℚ),(1716790061/39062500000:ℚ),(657428343/156250000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked60 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4969213893149/5000000000000:ℚ),(74551623/1953125000:ℚ),(2693695061/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked61 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked62 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4989489590319/5000000000000:ℚ),(2342630883/125000000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked63 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2012493561/312500000000:ℚ),(-3002415451/625000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


end HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

end

section

set_option autoImplicit false

open HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal

namespace HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

private theorem checked64 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9941261859689/10000000000000:ℚ),(23842785259/625000000000:ℚ),(1995477289/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked65 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1988949176487/2000000000000:ℚ),(23842785259/625000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked66 : ClippedCapPowers.Valid ![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked67 : ClippedCapPowers.Valid ![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked68 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked69 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked70 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked71 : ClippedCapPowers.Valid ![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩] ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked72 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


private theorem checked73 : ClippedCapPowers.Valid ![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩] ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩ (63/20:ℚ) := by
  decide +kernel


end HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts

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

open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def clippedListBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ)
    (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i * (rows i).bound).sum +
    3 * (List.ofFn fun j =>
      |goal.coefficient j - (List.ofFn fun i => weights i * (rows i).coefficient j).sum|).sum

private theorem clippedListBound_eq {m : ℕ} (rows : Fin m → Row 16)
    (weights : Fin m → ℚ) (goal : Row 16) :
    clippedListBound rows weights goal = certificateBound rows weights 3 goal := by
  simp only [clippedListBound, certificateBound, combined, List.sum_ofFn]

private def ClippedReplayLeaf.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) (leaf : ClippedReplayLeaf ns nc nb) : Bool :=
  (if leaf.objective then decide (3 - 6 * M.core.parameters.k < leaf.lower)
    else decide (0 < leaf.lower)) &&
  (List.finRange leaf.count).all (fun j =>
    decide ((leaf.rules j).Valid M R) && decide (0 ≤ leaf.multipliers j)) &&
  decide (clippedListBound (fun j => (leaf.rules j).row M R) leaf.multipliers (leaf.goal M)
    ≤ (leaf.goal M).bound)

private theorem ClippedReplayLeaf.valid_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (leaf : ClippedReplayLeaf ns nc nb)
    (h : leaf.checkList M R = true) : leaf.Valid M R := by
  simp only [ClippedReplayLeaf.checkList, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · by_cases ho : leaf.objective = true
    · simp only [ho, if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho, Bool.false_eq_true, if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← clippedListBound_eq]
    exact of_decide_eq_true h.2

private def ClippedChartTree.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) : ClippedChartTree ns nc nb → Bool
  | .split i s l r => l.checkList M (R.bisect i s false) && r.checkList M (R.bisect i s true)
  | .order i => decide ((R i).hiM < (R i).loS)
  | .leaf c => c.checkList M R

private theorem ClippedChartTree.check_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (tree : ClippedChartTree ns nc nb)
    (h : tree.checkList M R = true) : tree.check M R = true := by
  induction tree generalizing R with
  | split i s l r left right =>
    have checked := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨left checked.1, right checked.2⟩
  | order i => exact h
  | leaf c => exact decide_eq_true (c.valid_of_checkList h)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem abs_int_cast (c : ℤ) : |(c : ℝ)| = (c.natAbs : ℝ) := by
  by_cases h : 0 ≤ c
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    simpa only [Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg h).symm
  · have hn : 0 ≤ -c := by omega
    rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h), ← Int.natAbs_neg c]
    simpa only [Int.cast_natCast, Int.cast_neg] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg hn).symm

private theorem integer_support_interval {p b : ℝ} {m n D : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b / (b - 1) = (m : ℝ) / n) (c : Fin 3 → ℤ) (u : Fin 3 → ℕ)
    (hbox : ∀ i, (c i).natAbs ≤ D)
    (hpowers : ∀ i, (c i).natAbs ^ m * D ^ n ≤ (u i) ^ n * D ^ m)
    (hs : u 0 + u 1 + u 2 ≤ D) (x : Fin 3 → ℝ) :
    (∑ i, ((c i : ℝ) / D) * x i) ≤ lpNorm p x := by
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have absEq (i : Fin 3) : |(c i : ℝ) / D| = ((c i).natAbs : ℝ) / D := by
    rw [abs_div, abs_int_cast, abs_of_nonneg d.le]
  apply HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert m n hn hp hb hpb hconj
    (fun i => (c i : ℝ) / D) (fun i => (u i : ℝ) / D) x
  · intro i
    rw [absEq]
    exact (div_le_one d).mpr (by exact_mod_cast hbox i)
  · intro i
    positivity
  · intro i
    rw [absEq, div_pow, div_pow]
    apply (div_le_div_iff₀ (pow_pos d _) (pow_pos d _)).mpr
    exact_mod_cast hpowers i
  · rw [← Finset.sum_div, Fin.sum_univ_three]
    exact (div_le_one d).mpr (by exact_mod_cast hs)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem lpSupportRow_of_norm_support {n : ℕ} {p : ℝ} (w : SupportCertificate n)
    (kind : Fin 4) (X : Matrix3)
    (hNorm : ∀ x : Fin 3 → ℝ, (∑ i, (w.weights i : ℝ) * x i) ≤ lpNorm p x) :
    (lpSupportRow w kind).eval (chartPoint p X) ≤ (lpSupportRow w kind).bound := by
  simp only [lpSupportRow, asRow_eval, asRow_bound]
  by_cases h : kind.val = 3
  · have H := hNorm (total X)
    simp only [h, if_true, dot_add, dot_sub, dot_mul_const, dot_total, dot_totalNorm, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · have H := hNorm (X (Fin.ofNat 3 kind.val))
    simp only [h, if_false, dot_add, dot_sub, dot_mul_const, dot_coord, dot_row, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]

structure ClippedRowsHold {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (p : ℝ) (a : ℚ) (X : Matrix3) : Prop where
  chart : ChartFacts M.core.parameters p X M.core.orders M.core.signs
  pLower : (1 : ℝ) ≤ a
  aLeP : (a : ℝ) ≤ p
  caps : ∀ j, ClippedCapPowers.Valid (M.capPower j) (M.caps j) a
  mainPos : ∀ i, 0 < signedPair X M.core.signs i (M.core.orders i 0)
  bank : ∀ j, (M.bank j).eval (chartPoint p X) ≤ (M.bank j).bound
  extra : M.core.extra.eval (chartPoint p X) ≤ M.core.extra.bound
  support : ∀ j, (lpSupportRow (M.core.support j).witness (M.core.support j).kind).eval (chartPoint p X)
    ≤ (lpSupportRow (M.core.support j).witness (M.core.support j).kind).bound

private theorem bound_eq {L U : RatioBounds}
    (h : L.loM = U.loM ∧ L.hiM = U.hiM ∧ L.loS = U.loS ∧ L.hiS = U.hiS) : L = U := by
  cases L
  cases U
  simpa only [RatioBounds.mk.injEq] using h

private theorem ClippedChartRule.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (r : ClippedChartRule ns nc nb) (valid : r.Valid M R) :
    (r.row M R).eval (chartPoint p X) ≤ (r.row M R).bound := by
  cases r with
  | core r =>
    cases r with
    | base t => exact t.sound h.chart
    | ratio i s b => exact ratioRow_sound hR p i s b
    | cap _ j => exact Fin.elim0 j
    | extra => exact h.extra
    | support j => exact h.support j
  | bank j => exact h.bank j
  | cap i j =>
    exact clipped_cap_row_sound (h.caps j) h.pLower h.aLeP h.chart.chart hR i
      (bound_eq valid) (h.mainPos i)

private theorem ClippedReplayLeaf.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (c : ClippedReplayLeaf ns nc nb) (hc : c.Valid M R) : False := by
  have hA : (M.core.parameters.A : ℝ) ≤ 3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound_rows h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3 - 6 * M.core.parameters.k < c.lower := by simpa only [ho, if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb])
      (by simpa only [ClippedReplayLeaf.goal, ho, if_true] using H)
  · have hb : 0 < c.lower := by simpa only [ho, Bool.false_eq_true, if_false] using hc.1
    have hB : (0 : ℝ) < c.lower := by exact_mod_cast hb
    simp only [ClippedReplayLeaf.goal, ho, Bool.false_eq_true, if_false,
      asRow_eval, dot_zero, asRow_bound, Rat.cast_neg] at H
    linarith only [H, hB]

private theorem ClippedChartTree.sound_of_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (tree : ClippedChartTree ns nc nb) (checking : tree.check M R = true) : False := by
  induction tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with a | b
    · exact left a both.1
    · exact right b both.2
  | order i =>
    have hr := of_decide_eq_true checking
    have hlt : ((R i).hiM : ℝ) < (R i).loS := by exact_mod_cast hr
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt (h.mainPos i))
  | leaf c => exact c.sound_rows h hR (of_decide_eq_true checking)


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



end HlawkaSchatten.MiddlePrimal
end

section


open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[974190922493185656152735075838724600387026478319424883972343329021458942993291331034417552303245804431582567567837144809134091843804919898293406635226393749174005862551970697244054255828301473292021259470607274801984782990317236431967994035484115238561531827978701158764080601366569817479268035398799945121540772838416664713121208929996433976230804221962956262401846703451097483605619395344828044020702095317855908,
  973613736915767605712900842825419712046512699150184259468774032743073715689328770023167645721239025481796602746932651647638121195843672608121844950812026149468034142551787651865946563981045455590392532695379247308814576528134672937436784043150305259366908191311343916702386334496679167273013736836991153823236470323239162962810865898658354705234727543905438869559766338232362017386497696931164621185763478238202819,
  971438684444164274913447291694933493343879138142626260299987315083351968974613720504078823919619460806662176673650705656097686533931510820683764442348155767269532060629602477517741039177309541546225198730532776273386168338561474837250280736488324376129529471637691446637062363202344472763888651801594904553766016942398641044844051343264338734942844968275392228514560538607618435940867996328917860781405587725992529,
  978915475079036058235791429166390180708220979270756807688949394948962808397161842865566346954258402469555886619008336732278113229862491207658467940682068966218402769849549164031306134512946810474471389767490804286911643945823455984596926539726196370456946631375208146789677676787955416088371065910877472115451361738925146929014005602842323380219739107941065448613349206030920133872725182986546244103935904285246166,
  979000631670148788982743678139841495619218199879179528155871335075682553046659818899626754480041149831084534711500093669417538841753287051929347390321401291339286818962626360857975800730496972867020267637675341830078761745527033525863537077302963691374101815074315344047599474712199630176025427534594858141247053329320652638964428739356770177873657175845902469333382590212713501520356540594922959325395317685735420,
  867524256642257756352086301279641856551635782331783216160876383296006664893875350926489203947618148970396255160362148338964085331245431832518491826563185666100323126587564028643050053200640704788507134519607964985954335593402298133720643403053444875855999897003023535302610982532491750892895233640650213123552975429828363380460465954453355013718223041980776157482320160765835523071177738563626265433064575425207907,
  979605376177515934418634734344067945261104242415566200890668536358725215671606287593507167172525763933550089701295523411959442212080143769262144712566840775999612093682111480128123246836282492787786647823130428071359131239301449034789802674305719249098734683947816165449547526336088357496178258685436865529984596206351131389595449232158617209439372750896367214902392772635435882263553031542237004449980364727320645,
  419888063688525948532953967340532631674891707882859747614749906594215050223587374395197426625010036343340526686432262998550329336192604409124494072843553191261368407646545469406797295868925127845226292024529300738847461884772873358749315763630303156094970500800224341702620614106120093995205987174625689092989004118021793354192619120092969152120941782639190967889980013304618287623384100432152162101555814714435797,
  977532408489832695114443911508539422222963952360404847275578099310963531306505946040415202641817015569589328048918451735887091675782265670773814294259287952442966093852770236363895532511827036649093023109765245932064575075417137850913766795313967710619778255469085699432861782355363566670770625632879685003791836185473960895490450515126123251433636451407839532228923461590526425127208328196185152609787907983953618,
  870520543225246351013568234727739062090294027271202311744985276060938247360965509468527809734228185804447661599959790483550759782366166696975438366891277123619046648782189111067398908052267959067184172352384170706718188250645212208339562784057595967908355688835284999329435462495477171284190543288950385047302341457880746504730144912104754413981298823535669768147961102985764246619150633577568860336798416421918587,
  978897817926421134264214158404076851828810068086894155877367695671715276239231816491199940692329584896889285230569461963785822454814509586765141485623187399549662868027615390313346372040079702006077277558218349392895204477064339191068569188564402416328592472862862919191429943786846095990102749901265938064263441463331583570445162368159529167712910176717878798719053245456497817700573958681904766364466087153099546,
  979994390801796604631613076802364454430306256766345398666253808773534522998737551739753502034411426045971075369516187043656571234968270364163407275552845635738596212768412910044299220576970688344480828135740003627650792973220625157205299086995074483986164054060191801352092778454179482182744964254577780812001874485415479865095669847861936050057992473062279442112556384147572552953688692673802994211685186076143174,
  973091103702420484084076856174763388431776145180286847374088810479442651766134485807951761666716936072087607950851567314708501485309430788405749045862552816968829791031144669224609095355381015214083621990370611152729316333739956422556533192646582319339321654652340478726825355537040838428012241600057832200327566473168215206639559559796837494669296955047870378485899089166698971993832601133785573559262537178919001,
  978862681759635500409976317560412735352917977230951777373352383927764224606134408051789658955391333299989283418811834196136624932886114518411298114932142967453296078496143409560818060834747773031889731890572183954810781428688566760407263510122127162419968833038757006407310205736361449079644182356695840088854099529098644372436609811405758701103307858116802008349437963105305543278281245866145594373557687111202155,
  978844518763921460726411191864783140541559280054914029200726669502328871839490584642154920542980841960933127307934989908373421120379180409394925099420711419261382120248387458409033918779236254494387589899875223113209131960675259220751807874786748523238523210661200044374436386111185460637328474713072904926829753870951946070792416791352697061347310006221685991852543391109494375317904392939156861021784254266782981,
  868981175292906219277721011192907604797125245614601557920895130038002014672466749301807444416809518569990995022248453861482275003384682666531420206071421880222217215745032054541042138357010306173472753851669844167737415386080063499301328953526659254450359348269673080128103186525453437810990702540996333958809519717681587521443975945301015265213022106928818346104176088318545428774987050849353539782759066252259547,
  866739256294894751654028852674435750771139418864809315970346490950607043580538066744524007015065107777835056326805161348821302864660883294024425007155230397453412350590972717097614721449264649567641058155793074060463812534497610563287492136526227864256767130196837950694098789886666993886213791607725197509270933256155482542252098172882402395045355865838123927685571895191221517021816432598045904437642049444666813,
  420702332894706231665463284533659922076990730063264199550564384281105085350752801000066273780171262679000918952813040068976398615665825623417196388008424597029740756775192227186368115836711817029294933735231411956370475599287783463340539641769365413280673327153853751319480254255829253302703731932902219514697473956201702004908006001888231668709672806117283300355816781899626481923848673633566183159582114874307102,
  865633238411150011534923572762677222189444163022373482132285771831733238970278953839362918204459496355843732689383854863316753398756751146348805923787321228802392371869211663407739432507057978033562373246838712912009915898976001352486006687894556557762525652768723844773086757748593170941858890827348103602748417873468777813096939941726033264757855166013484946189367332837102987458866836490891721937959871366157959,
  864161795902324936287753111820527362403375307678967253778389547466355701059870636532919076708953852850970138721998798674655547283179037777320577843778482282294686844348057291438622895049628487369412508001392306891943897567968846888749730682724741126128251481954538658028781724767313210019126812393563508337361174547547384055996196062212944338298468269595927623302144278091774288732311711904774868131120489073736006,
  422278360617389480108731514311707277430173568440915555964294951853482282356311668088802412699724154635783661022252334847457261085797378120129211447563731812056010794188861395553975591483062823193389048976511635880401664798572323617564089832923130918803459503978291521742314459856843428440722752043730112934618782442375225369356857200000629287321326154922376292390630628885915795768682852614811996279660204920609088,
  980997648191739364582277644773166533699531339084232360313510488562562549539419368117503622985769853729853550872040017835076823527464487176347207121428570145402575838756121175702775747954592429606814448714159141079571476833655794599545253928786586490948102502470131207534091781451865028955179197686727846560202255899842143583802532454786137687409603259605606244687260488877611721286320254869687356952655497701773533,
  980817005281695339185012575082723592856280699530340827474130110553774214857902071524905141755426195975144252141626406181678286728269730775139696870959721604181193815015532072191911278565253095052496086256868079050893295526208154238902463353719582422017326793335868631356193973002914192338078873906869673922150711231092797686371152128978427335295975141625447719224178385375627419782556989287971490945122888925530242,
  983437236509532547902133880586643059909555971622771750218096736953423947598587847579672922212973854708849095103789123411165577217905419725865709665662868458696718018398844298629738574166817738096043628582902717459498707265850467642395090493775070177952714131497008602601434827423743712542655746323629389529966192841918598396458071649096587314281945249816180509211213637976597926063639203273759531114368115637123247,
  424347185364639327192332239797862878561491113218547759647439164051091146252142751466737694207100638968090211044129172694142009437329875141220373740207763158438084804061211049773516800954590897682367758961698064509879101167043006803255574076393513284589605499244024889699641149546567429761791603979640151124086202327904743215416049398250225329080732598286323688953241817956649993749701493066282151328345621133863352,
  983900778979877930798265064703422033852623370808417670185367295848143850405109945903542155812654437394870310956095234032205151668036893478180729629927671936191066960097995888049268105509271005682127461177525933454445348285134640613137413317265007008936807684406109183367686542542611581048703362341084539978105747500679917798133798996907673229174342109970345738705630896341561030937865895205906265487415435761316660,
  978133206666718170319798341230627737330591574340423351276186811893579692430390658616819719360697553762068691585585695179791922798957682359186538232729696160839054117012918858028207906738035787725216747763704624405607208632323705195744836598647200748874280473740950680507611436549414100205120720016279994626870974317773098378219987396099533187906313599891490342148633785466022829853552392272034234256586844873149429,
  867723191542597601931884522628882077103904975780185645238999108850734725190096353346697932464402679128753423944094639249357544659951640435209272695682040110550730824663134605259624700496144945067117803158309159863060265020077219654749013055410947907772479634417877038881240750710958057360008299789606344944171581094460986104443435074142607174615197059727786608024680818933899765508826016510901160837994837886154065,
  976903424818483650881493693240544470025913612076585615929829961117444417667918980763281152203484771057154939964741226469027926184275013448573657870560150901200793263833867444270755201189984024515060925307437712403787356237650598456272419191593120769266708881458692947031020280256781183895146060194921530442241052352868666919522215584694903013915931638033638785216076531901113403874995332365969806843638128404911828,
  867245913643937704684960114328273096450211861405609246816676232995542999875784483471500148884777507783714653593967839188183867513492387412593765168138817496256285440575870079931582548117857781343497714041123906881559918237330992627851819656707854807150969956851857815303448485259298549145723256677938375393879057945120685003929841064840007941769006484573568627254381216107884280962291872160541805424902509104466722,
  989095890243211459316615068712818520866068079776423758333640863028741383063422625942380848675629239686168198190227049242040358775998282774154477743948690459349964241699554480319599210093124781213978287341374653935933355077544648396838424051892630950772403148088247925816179268095864650481156737992723031281908826639506125523869454393791098616086779927446412704800161594604382133176995214860379902407618496749875063,
  870079064986509782690592375724763515090416941754063008825626562768991746621356727166958287894535989693387294594627066428070486506119799125008251322793728774449686632909177286598745137601419685093371481903615192098241110087187495706737394428091807518345740947007818089582505120948343853466080162192791884473007729454677208729323118031166375235287328217226222547512714574868099914077218413178242869642058197942298025,
  983880447262594599442329498221770911108971274570923043321604672356304268915812283307746080410356842549374737394953351787541020671246077047854791539242874018813390222226306336422690707982490509615587258215961713120734224154733526099205010675149339356567113739116426497241716304270815991294605415012829789401165892520621221061515685862683453685285803464948820187531537802205985356921987094947315470664490957689576018,
  428718525083905661001953835008922011675067676029617110420236707823980927271725145389470536551620727893909683613920285367790843211123363370618499440924499947373806228315805319064478512494709713234584694608654981808258561314804951453914667091839074441406867854854362617120138580314106270485721531596527842146643253124000203961254694289268225722423500805542733495671815779704300409809820824302417248104363881006946424,
  988777920052789952546432344374461388790536953809739698644863782120663760236556136529603489441594402384687072213698117903968017929695931017892107436521235541316042978417075934839284046273242984397536351717185953335693979407679018758483829505439551446121925119763419953065976191576304578917238964815476545827670036064374685038892133957102486025455978841618680932061463725189980987911053021011025840764924446058252108,
  1009728016520843086119616606578679355744767236594137942508719513237404231414663135677637198398127713207135301098297836755208725944524341847740807181900295875754555062939297148403857853110783802312193957211008991516619941351978001062770845980159620544292104002731570797408611932040462011384328753007612273144606490256839996413893284976008527741132467120806551775246850686610729622283410335093687111783206368094940678,
  1002905831241837054427285442877057229757112906194072221540486052019538283352511054044822256975086485658881494235417562052874912059047830624480740206037708264828074585485839759723174573757500656842902033082168407497310183971602610777113208904072715279317126322876511729381617309612874911120922444451134503806322773720734734184513194913087731550757969650317830825805315253779493370712132876628606544582240196092898702,
  163424855670484952122328060307677410589832367956409235919104304799138911962731258069799277936120080668263484249110582986747199831791615979136328303496436692045168938831264915145502423683940709018382860757291086176230031805590986134448354334371263699453400791443832993377625359937859259]

private def model : ClippedChartReplay 64 603 74 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988932811019/2000000000000:ℚ),(11931621047/312500000000:ℚ),(63366479/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4970579787757/5000000000000:ℚ),(11931621047/312500000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(28774701/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(998565670011/1000000000000:ℚ),(2310540787/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4993026094231/5000000000000:ℚ),(1155284671/78125000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9973691385787/10000000000000:ℚ),(7093299219/312500000000:ℚ),(14373073/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1152111/6250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4993924621139/5000000000000:ℚ),(254559127/19531250000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9973301322921/10000000000000:ℚ),(7092522609/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9982916220689/10000000000000:ℚ),(1292304279/78125000000:ℚ),(90613581/62500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4986648249579/5000000000000:ℚ),(3546605859/156250000000:ℚ),(226408213/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(849756449/312500000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1250127821459/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2495980740561/2500000000000:ℚ),(2310315903/156250000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9971566129181/10000000000000:ℚ),(7092522609/312500000000:ℚ),(1319724187/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(997484749891/1000000000000:ℚ),(1463729513/78125000000:ℚ),(2700474113/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124720501633/125000000000:ℚ),(2925764263/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4990356219911/5000000000000:ℚ),(2928573323/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(57404791/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9960058431807/10000000000000:ℚ),(1162458891/39062500000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(28356423/19531250000:ℚ),(-169246191/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(2490053398733/2500000000000:ℚ),(1162458891/39062500000:ℚ),(9280131/9765625000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4991535853289/5000000000000:ℚ),(1292304279/78125000000:ℚ),(4649719/4882812500:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9959749882589/10000000000000:ℚ),(2324843739/78125000000:ℚ),(303645221/156250000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247825749031/1250000000000:ℚ),(516905193/31250000000:ℚ),(304276897/156250000000:ℚ)⟩⟩,⟨⟨(13/64:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9949265867449/10000000000000:ℚ),(5480067507/156250000000:ℚ),(1764361/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(10000115210387/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(19/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9983917393399/10000000000000:ℚ),(1219407363/78125000000:ℚ),(304276897/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(25/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1992426740521/2000000000000:ℚ),(445103581/15625000000:ℚ),(303645221/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999519221887/10000000000000:ℚ),(148999511/156250000000:ℚ),(148994739/156250000000:ℚ)⟩⟩,⟨⟨(19/128:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4990574559479/5000000000000:ℚ),(682559301/39062500000:ℚ),(304197197/156250000000:ℚ)⟩⟩,⟨⟨(25/128:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9957167845887/10000000000000:ℚ),(2424169573/78125000000:ℚ),(303500227/156250000000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499646275883/2500000000000:ℚ),(57546537/19531250000:ℚ),(148994739/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9955077040149/10000000000000:ℚ),(10129903071/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999920779433/2000000000000:ℚ),(226854193/156250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(1247111646243/1250000000000:ℚ),(160123937/7812500000:ℚ),(29741683/31250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247053499197/1250000000000:ℚ),(1601188249/78125000000:ℚ),(304108011/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2494184442587/2500000000000:ℚ),(160123937/7812500000:ℚ),(226408213/156250000000:ℚ)⟩⟩,⟨⟨(11/64:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9969167285043/10000000000000:ℚ),(1945366489/78125000000:ℚ),(452505113/312500000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4964918909411/5000000000000:ℚ),(13735646327/312500000000:ℚ),(112786463/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9953351750869/10000000000000:ℚ),(5064460803/156250000000:ℚ),(10294659/2441406250:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9928119678027/10000000000000:ℚ),(1716790061/39062500000:ℚ),(657428343/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4969213893149/5000000000000:ℚ),(74551623/1953125000:ℚ),(2693695061/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4989489590319/5000000000000:ℚ),(2342630883/125000000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2012493561/312500000000:ℚ),(-3002415451/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9941261859689/10000000000000:ℚ),(23842785259/625000000000:ℚ),(1995477289/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1988949176487/2000000000000:ℚ),(23842785259/625000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 603 74 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357842633828258011071240930030109853818097121193793682141974542362156643985269987012314139678247576895669445164075483129343716811048797420199208133884826380544098964439211139005019184670993966938944521121899177499371838450688467586120302540964096 (-104904661436646687134577/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3354978461160022177598504326598021431092723391591649424701667724815024405969857213697233554937857959370032982832253931424296723468337850821439751518583007209969775985398651144423597989390207118030129967566572012550801365160956864708001071782121601 (-20963035997006611590389/5425000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357747484387932529627466684025784015074294082032147592787378073948785742603284622283732497151268233006560091291933276792941932131556616887826586067269545284507104515963197375127558115497575654668558945006939392658387762262029167712474833087058049 (-104901688328793882490841/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356100693198462233057158334692971744956457908045171582958640048762411014621796827179137036074291706137255100789631965278966063063249840629714024751949465471458821903050230900912594390334844044400375650961774628544302137960726844298292027247456385 (-26212560235857128247993/6781250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357664082113659188581234164708993173167513382494449095200520547680007026672450119830345036844848792091398448666791710584859921461998218548623106508892196701398578538571999724487434552665913342830414066348839315912852927938899707619925913013653633 (-104899084479366238678157/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356797526753629588858769190666791546960895246065352738230253068625330306028504980883583563071421541233593678822974700698165085611583311474556650298871324708401325679424301952395317625687682487011850461500152036494959404167262184863194883897561217 (-104872012052411287188171/27125000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357895925849858432790692341948657188915856758347821800048460154641117631749995415374689173986804639927217507599826739367745795824941713484979824850741935763219605770205036407973209513539534959765794270114848121413463117103865222966355082324525185 (-104906326605372472872029/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357894493268632987708727220568867815714892345334456278150071920251906621900778822911584936243735077052803019284281608340473832680915273660092514797505001551453777600385266569244782138168330749628537733603802675992321462312335723111116099987206273 (-6556642689820757371209/1695312500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3346949546656481753123048764068352380256102666482098523322180647830494640701926116094372211976465513734461030094083948173713015500499666823466936979221463036662892594952464875098585939891154767335800053062311627138632034050189478364531647021723777 (-52282171477203089489383/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357830834568343501132186801714984044428956295000555850831600522393973470620700015206151621257893076709407396904448402469496810594708608884366134128178509261623881631078846449906423338781104005811891877101750100829043404504245362841923181877276803 (-3278259167458573730401/847656250000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357881365615217522268830325951410210648881060194925019353023766741431902190113498665575098655049602535054201788679859420095804112371253693072522485417259490334023073346348611638334120737180791987631023246903439183072255352593980389057285368467584 (-52452935307364505461591/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357894024423867631815172927766455210221080162183942042306315666309709261125224216229406245202938842927339113778739511968419243696141130732712310299949636365147170848142799567594089657996038089433830537849322633492499495373982488859063974017294465 (-104906268638842677034527/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357895248629642962379886970962273734591331322479052766048248703840639279068953133498949787651527101742941758566942625130190801501707471274310671644311612094323771645864139902379577873747430249818453231031696548910958426198095521769891677193531520 (-104906308343205639052197/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357898895200035241598960503014080312017420529757626468448409888993071017569089604791694277737214282348813409051013415472289746977642798211477968919494767444922211958860414094613371953192151015574901661879276337260679271134422648973604476158296342 (-52453209327288156963367/13562500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357859590380585272321562311745152562532914943357507900042005839752063680854801436563223780512947462473855019688846762991488112712678760453269670563491913341139606443872508112380692683400919512905668117254381404708032065759164332959260115856605456 (-104905190792894720857617/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357873238972627882905733506052104950578947209442114501796588416636002201557926994063468126903515586840001419787071402323960399113684124631122447109910459683499964093031288705219904377248299230978518354746870253064176297393828260168569137039675520 (-20981123380935274047777/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902593864290992905942619672978539185572847531518405749252073772850941270699691101644986246761865303479247252340351979799280517239803133729846391920279677948418503307713874732798020364914731499580486286983844157639401122650332315981271947100438 (-52453266768354833295209/13562500000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357868602618842475121101309034922617526670449486565189915809858857644697493212536944718338684015013206382238394093354889125249751092048393034545644536948014243089065078483528103002536534912331211857990507186449375694954165123444651391881971159168 (-20981094303077095329141/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357870243575519441429334647537006723300795256932133291730928787253033587438976863318762565661044482251587304877242646606605740886814305686247299418125612762903679882917233786253154057536688376146671916345342766845254273021302818292965730534408320 (-2622638107778007177431/678125000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357639780326683034642040057781112632828728418046241523870395309759734850794452895764878048624560815498380981640831608430196252338210686873354388883459809557950790385988652559072361596364821912221418861491862977811772862840434373840589650422149251 (-13112290502382132825143/3390625000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357827578701921055620872934930479768825697657304879643483881758946541825923238760379349405828591353665880480929459181856060990360678367525048377443141803257916935666890582689732255965663893543316737274530998603497945165793865292829463149929767043 (-104904190762854818008417/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357897827275849018365856308069152797727666732082824708741959434597595161389806229341207865577760496441647455181417420944258839469259729795120181775423335211138953712737336419127947891588845071960893256461222211728246007293915104572074634334519568 (-13113298022019401712781/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357838414225375212984353055354292660669498262667751425513214946476141541390753257752454534114259084891591006973798595932970217051969152242585733546057783093572200863836821503152967840000432718442859831496272402651114035636917338802316350729310336 (-52452265078244048092461/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356849620616386855617104257373964544626580235769169299330903672829820200952972946886164247899868679480260494505600018657639137051384580866630141091081536592834602755820461521051089160999191050763112996200564049414048045957029422476549974772760838 (-6554602355662993201739/1695312500000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357885454983444156987711624216363099255942154679161936733540592629319816951836672741477463614152005114090749010255845152186262800316073599365874672644725336808298595199923629219245806873762740717542702874483525567909087919482549165447027107508352 (-26226499516675907509533/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357822265127919839187137373880187927651589639831729538363816484124832363745866870016226692142676343653713140949084179310066556065699697928055019643288200886703766815268068277050971064400468866144271437725666507375051892542647846152476856528871554 (-1639125421199335883333/423828125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357292157980506633551200430624198975472159088782298849217641316504812877000856395519530473028415882841750909055409628432029732334860803353379424043766447598356921132682970421086097575273282829669128090317507266592134769528359618070974461691785346 (-2097749268295097282189/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357732950200223500127076873794980383243986108019218436182997780858899769870955209273067349681787996033900831194437916995469245261252851043224639720122286792468623437879733477678399473674946609281697104953537518022627533315064614793367984443744386 (-13112654404437782520307/3390625000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357802208990758563100455773109571328569744312236946838683290905665042235639500478108288647567850891547427970400124334333894957380356023523099289156333596405034204717213436088048376349658856039565207354043729807738154164411722571540538642350915714 (-41961359308465044093/10850000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357810049117103575029216857344307637206294092997029688327373536843632790864582589700055803539706924670458137928001768788244550726488569491341714740874528442329427172843303297634380630265713098447410376188161605357758511880351291737320628730806401 (-26225911036729843619247/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357295544081585204921554737556929932584154648313580186435555895439414891940036059331796562434556456251095978873892919872129886509832585667710997861272553272581702055827760857204657865427053746996340180304372841848696022238723941747098469282979970 (-104887568571788042366559/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357496991048866661620164453879262774401995687250209173689290615627151416107524531672372260844856028641880522789313332013381060303837587504305808965687784534674872655684506882678186288547016270996224766337146658021167535786523337458959930304282754 (-6555866400210483237687/1695312500000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357581721716640265763605551953952562466608809795084211266574216193612082301998207498897901214579754698135065309229470462296659229990433580411727227069069090789713455005288864430870237985153510829555053386034276470652971207031911575257639064781086 (-104896509541509645659247/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357899311950937370909036856983540528141580756933919204399454950975366830546648640894874311683017946714553220989603804737859322743334353537961603302078866171495372927435089470928908649784789000598722641983394999443762662262612546815403441633144963 (-104906431388549285400033/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357895404911230937013502293396640863078548754501091299441210678196848751793032452079926589396414021932389642069688267663265133954941127174170790062328791816956761063689364926514389866917795373106127477077407900435378959276556749659015459968991520 (-6556644353389736174269/1695312500000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357889961102572413604694533781474110059013687613587823328701233922459977578222573000907596437413974437586124176726769993062887730394801104001127762689438134536509893838294442745355913964299567831058591092870161564341557611159611634753509068718356 (-4196245568083758724371/1085000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357889388070082694392053836019842037760345023830402105525130568368360291531764114012978663282621200811848779035899957537691269975524632035050678354424787710625339672486237678924832859518314000343389691259170315762447275372075481078293691134984470 (-104906122103439029404901/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357895483052024922938543301054907330922481414983902161210323800958395213171602265028021669760457660915024480197925456307900176891595698766224212744242792475555475145026675598424660497717104255317512512204765215261617218456166289206559151669723429 (-26226578630002180297431/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900041265016149702496052360208380607412302396283361181448977575292900028840825983980878346772909666343381502850631081801037480975600099811501821946986588966869826250318188060929701651311129848963559097263943153231653837709444634751087856140583 (-104906454723237367796857/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357778063485370928961001255871587405711255310988156305437468685916749553754389384920918246660766461299266928928231570452472749892588061176839183910788667428376166339720366535212414700529767989699194116317190499235088028946067556046158365800612112 (-52451323303824073443207/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357848338106229738924300370733533625847203418227742407944534936859389079374643603922401967576507645858594250656912525589537944013332044961926839091358580497334054653072249609428964787056682963945852510317569530378417949882457779430317674242986113 (-3278276206881384859959/847656250000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357891081120621894539606712768524729350967536720718179366823097328760751911805402431664130003523225808471165310638306037178559539801518033746607331382080930991381398153130459485519160468643434965843981790559254952591682929645700034644187483029782 (-104906174827981221528801/27125000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357887564784886323483607426382044602720082663510064712162977112006152851206638367152129148773191488000009023310552464638191064137813106003258954983744760025842852146688482570403569461846472671618942543602801511282122768492943246646101613172420739 (-104906065647007708947271/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357898400308339312734008087518139053385346889474314486556951440802097313757332403133008116560904042360073825264207963268564101070241712254088006198469286628882058011574986638483918951673786626009780771749681222803573698437514057723636294638453031 (-104906403530839640820393/27125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357900588250574810143899873285264436414984731483424927897114169366743088118859998571839897876172611936860418818272429670385358870646234870839328116528915839322769607382587541163877286831735827072710809948279626638213916555914987749579235824951427 (-10490647169359658660887/2712500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357899624514114071381137282717657426499160305562487121494099470603050551595968440372590639748289540662079634680092888508529350654019471484745694261915158032128081174397665730563011016426907840674118269582640296224647087200231733210487677821829248 (-52453221360344606441991/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902072925663821785740148403464458750226595004414385672367828375594602446116575962456541748767862315418868496025836882935508202748328023465833932883563829238418130749129920609667163271927520045668377040850153846902427336965760662322440990703919 (-104906518631477462172387/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901734315555844001377945606598070391921108306826486726884147802657356433368060787152902421824617205106609614894751929238950802324669450770561098813573924691696413123920790964805922975213150451652491823336289207393582095394939434601234259329319 (-26226626758109937983457/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357897228196427587675384432037520733605061350363566461774965523315187146342710626023832157146182065802855276862372208406311405166145412442314186900746267746312695225823331386614190387845922839933066215267503980151400512942990363661717083070017667 (-104906366596815693451761/27125000000000000000000:ℚ) true)))))))
  (.leaf (decodeClippedLeaf 16 3357845811553886021176514493409271399990132862582579866916783515213425611130301353061284780119386226372955335409183487303486811377517544502590846089862481025410555925173941370935847539899217462194924376736229264515643311992531931543136050209964304 (-104904760662437345074579/27125000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357902802239742293612692681796293938603362646135046824971280807376776271773246188584242258591598740085238828717222137866579375782980461048306439927906208816370472924765123752088738734236326452213153152870414613658634293459467004947197727767158912 (-104906540086349342863111/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357894779784877446824552814540684886892278913996431711306680562215153707156506131075660512363399689194881261250737636881542406848566378289287431722158829980024598170815798689448731440092500915641952840930455477696122001145872241720919991116578944 (-104906289376948485385689/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357899442185594426371411854512040562805765508999271856788445638998258748242587774568523281818571962624855149855226442743074270757339703488587303941928889137078331757278944296419519776620934128787636238475192057435399427697181669285484690525208855 (-52453217488168659856121/13562500000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357890820651308391914651513271488483393865422803850061804926146248912936374215340994694332902908399183660701747028698052126349522012714939358480080227112845739186583319450204590722516867187946082209215910414963004056601853050872751904378371989632 (-5245308414760762409941/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897150055633283203038040054247003676128181595059172117484423091849837159108408801450689718594228175018160617135044151853698570386728671706886618052180274831498652071672451364754773757134394324258117052167826178184478779279712261222440122847360 (-1049063655420458471977/271250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357874567366128343204405745845000816157515540985959366442181624188720899599472306462940606450837401896141865829435732347032114414792004369817961178337137558543302579259995279304211598256466271975708015017690633779432646177633425870950872188444800 (-5245282968098395567133/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357890612275857433361747417796256034354234205289710541832964462991504168917186060305823695361238753996277977760494296291513855766346109656701080985969257455136922849792375806695154740563411105239872807134880318609583325790095729491176272920117377 (-10490616074360939767701/2712500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357834637420324822999941426309209886615910227643231490130674269631027257250226672384649965351965296327819020019166911254722071601321343796997120854045291737666278834864270061098576506657113464220914273680075337418668424426139374417113022764237079 (-20980882782910936523847/5425000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357832397384226170738135329455487274724768663432447533602269070925114772410823143363406583168546562249092279152590970196924786509826505738871672382654292175075445197806017286595927404901809339951457433548181883997867746633972790503051538112790816 (-104904341497569223400499/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357552783575878792568584734853500619556700187870105420796613936713163288580860978825904500709790521431168317509301442114507218372878488316483021068941393455315778323904415074004579983692162415389928806496591422579685020846032359969657095759487107 (-655597530359687850597/169531250000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357860215506938296185776802771336544183209382257312452724170478830059035160779230129020471820153122216333893255807960718343297279773401964314511004427019307815220063207239538638076133984520578327925256550333595077846633652446778197404857618399363 (-104905209408365052247787/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357876546932912883171320475627692385765406362441718368175776695733671733740558413280613264069096645936721436544209001558637146494486723337243206684475943576311682943572292688259636105725154549292876218640804461736641798750065611750383992661426448 (-839245782983367269333/217000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900458015918649767195766630200319348780824448473855760326141810176173463392693792530364905857021821618681311813390307418875868723482774649301609185265655981653650348036687348407533604406184508283579173323833764781724627643257617652603559428368 (-20981293710560213454479/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357826849387843065074804982258865126991847009191171359337391425478910986442879067945324252003421115856857483979397483521257623470981331248094559055984654442481894400901606946228180101390188620893799565266743835899316566340284375057593635077582976 (-20980833632169408705273/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357879281860707250095393322858804965432952743047775531709583391482148116921672810534504542980773753170935330398144103920323417365087634126424167495707864080131395545535595329459016300287889581737282139540018503142299851448265422754698794348396823 (-104905806402605439118197/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357902229207251663275945858574411032703992503721660812068268122304885789364604139115984658535809945434127559567881685844467478304600465556479560951724015112879566553277108843135829649453320450395295606023124866266138614451589837251972090791543072 (-52453261269443676178083/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357757798972758746111558153437256977772208566369277167722497768207419776023962983023631842717283454111528342928976521146878767559939461913973376283950054844474176278635980270816193912403179739591683057936011694392538514372379447620338190381265027 (-1049020097137417285763/271250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357215397673733940767733392958217400514840013513825268293576809335478247906189632810968959836459683371702388512572132872354796508824508888666141227967723983276380947112554351520337672531173855517375295973631072481976134073722923762407631398281347 (-419540260683437408563/108500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357820702312037549583931851181275722212471056222867904679673718059905722010416777821395120868591108141070201895835197941814751340821887139291625836391777541516510958868714117472301011745943519604430308458078874787952190068372610979842525153382530 (-104903977904123841243873/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357810101210966827796734484195483993819600554363421820823747709462157501535265870316769144988851908054944220434621008630678363757244215690379513366088745366280551387008654670489130134878783941592380033697262052642000784887162792779261038949425282 (-10490364382210237739091/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357856152185643761302354609808134457619668342145179754233756683501802118708629088441654679282446981085295749906440408882244994354025140066899532645000035573846009508153478216239801599650664048723990879463296766823822461149354077379497735492427906 (-104905082957219028621559/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357896446788485777925325140080489220568401106816718560584176388301314207834059472827189852974114496912688237583639019284233012009652539372342295804510480043753903660290113416385014454451728605182665132959264589864881790587010206200344399748890754 (-104906343263383506713269/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357896993774045083897027680139912280331143270754919227728118028789382992334725883765209360728054068576628644215535142145303597347806111007885135665653265177849863090819839023955134792544167225713754916718526807258682340830419913081225902542299266 (-52453180186275152774673/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357737612600940374865965258492657720481674520569588294607075418678107335397426215412719409464051772756857122884737177992998326259554863422425419532977777798876068431888339502277043695020346009618488847365731490336507366465987134075784070535659650 (-104901380847885022547911/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357241158088866953177360214023680164667848478916802679017758632727460371195931781261339647414861429796420096964431794013153389459167328938588622843391229359492405617034816397317634076958576273962400973562487972178505182685063214008225108375113858 (-52442934676903664922981/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357891419730730258196808622674480536701616675695283930185305022767462322914453808130927594125804669654023636139614929668368856380425938527002348921236286254335036787535500392671505099638751035120045926929980675983171788040147498130570564689494146 (-26226546495708490911543/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357859746662173495968778693503312509427713363247189936426781317917162387875272277970554978855059119891809546744404212894285939947219812096049341089249297522968869490203332181048516859695091318901390521148489618491909528066437518700114862010609794 (-52452598250357960591217/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357893008593544354898362170570570161012296498374901425854653004017773363146576604513683837379671679736510923622371655728330230241297718195375290602455454945943847497529716041254646913940799750121651557565705010809662863118960295257372176845656192 (-104906237189970912236669/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357842790109846077476180360495456971932548143276074439508248935407407793270667866588320743244898728813029038163560060818709453763186856807523532462351732663105700259715486679489394401878898118934203109449195426188848542392190457663445531778740354 (-104904666602888187633019/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357534160019943253303647496206589108795791650849871213468153045878387486602797370568267697859853549880469599081486373516837663695212952749038935537382079862845754961104788044350826177799835312769231669200025945558105020124856307366955004127240321 (-52447511689926040868237/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357527387817784809620787497613409250228561642987180184896389787996415315674509172127041451698946625507908991292544613017803277351755198460445596046185051131815476949282842171660620420037377459852493784960484931970084793684560986207554472414396546 (-104894813393933311197549/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3357455394099455100643016516489779891390348528631330143819691132810211438293939051057560683277164564535553243777516046260228409431529359795705420276341988483412987404575665878671157407676734758972167376560956095038757576224065167789540519342063903 (-52446281154569253360123/13562500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357681663792339065896919972605253060613023358260370684179994648754212605704176656602877324318309764953407380472583034805940833392524016562375413796289722765430206188625810196858825597018362309318742343646278373767703227936119499988992529065705600 (-104899632599849659145093/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357807340236240269454591817839690557054637561302057337562068790378893677371695319079144321521419988519115415386798683186156158579330413218536027391563505515655365491399754696127198681907865328260370008683080010691735636078287603039815648540246144 (-13112944858862085465923/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357331150236779518435739435974449433211247997118252726716608864677997097251374693749456134016092870795707778832566978743134683184330138110786923023270318034727512030260235239717905821599689507271271640533524221530620863087285372388816720921264256 (-104888682909845995058901/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3352919581469214123563490456335395720188030496522765050630447552013661280789958615948546634738862425070178101212271413145080397450879704943967329746535377717181374460215169564350954579094925238779191291628841679526439321474721283782526363778490497 (-104750857519778638794621/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351430738871622234036042820682258628556171026569342277243281830097425037085087466649927459113305325006830456608152639224141639019425786029380450288907041571155746137392362977339436917600396051204632635556214074928731271942282610175552133712396612 (-52352171544741035563569/13562500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357741233124402215244313202193423576859518604249125606808937128055619731748885851412467681345213435476664512181854913925100711118475628355879522279417429289747132820497067680987275563732369632194453759012514125577112714551731914684848221559537988 (-26225373036539932368509/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347296205266197519866340500381311102595488127063375659199993940112321760838267872538098861057155962950776049439127835373623471861715609320276910036345171240622775565245523898259594535574120797363617965743829504647751771092049936463227672530919748 (-83660139369717677240447/21700000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357164501969820538035528732426153007105343642104095305483592959996768055163471693134792812503699385405331255622426654233810776715363839882252422741416752476229707104272904040394855850703990462930967572484100184619454183116678765499490323116597378 (-104883475392356784847593/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349297104487758085081473736197408433759189481514130891582873202850380385390602254302977651010168429878403081059671464233038319272438921301496234182035915549352981926213937894435830699472072187939805978725108050442771033853445205710736048168509570 (-104637683849351956629951/27125000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  intro j
  fin_cases j
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked0
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked1
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked2
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked3
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked4
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked5
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked6
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked7
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked8
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked9
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked10
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked11
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked12
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked13
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked14
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked15
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked16
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked17
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked18
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked19
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked20
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked21
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked22
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked23
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked24
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked25
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked26
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked27
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked28
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked29
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked30
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked31
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked32
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked33
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked34
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked35
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked36
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked37
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked38
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked39
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked40
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked41
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked42
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked43
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked44
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked45
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked46
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked47
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked48
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked49
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked50
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked51
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked52
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked53
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked54
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked55
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked56
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked57
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked58
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked59
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked60
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked61
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked62
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked63
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked64
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked65
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked66
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked67
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked68
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked69
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked70
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked71
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked72
  · exact HlawkaSchatten.SharedClippedCapPilot.Hlawka310Positive0BoxG6S2DirectCapFacts.checked73

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤603) (j : Fin n) :
    Fin 603 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[813362023054142185999740, 824808893675876225159226, 497859541176663973708801, 429612803348838625085655, 389893522545505752664368, 595590409473783516036931, 781505900455554385205096, 336059367195536361916821, 510339645732146800122043, 537752408190039995061068, 831157330389840751538970, 357208630081694767936491, 823930530192207311020743, 825094422484129007863914, 828822645639626002858375, 824964249640337291877485, 530334006838514950796978, 816176520568031355898384, 522686084029557039217452, 822049088350692887956580, 352764424019797102531548, 355176281763310176936935, 353755540205483469424079, 840522493860330533621664, 549695431990306485519840, 343196995124903050993234, 838316179425129745749600, 815754479361760091899558, 511643149865939780915333, 370184599602753744289168, 826543085512485668204557, 823033178957098545652763, 829077080869931637542228, 512985204291868198269331, 348015702398634870173212, 828983496047406815553972, 513956432563563382027462, 348509260882003169136295, 341321696087183932446313, 346310243226314355608068, 506583319431141599749089, 834437229066269616593365, 343345109385579142697796, 820674336771918888950595, 834298573107093417951125, 835875877785296759729283, 347270140623721988428765, 815769052134408827081482, 342466691332705630106292, 345989226592998893008239, 328982193440586776198424, 519377163221663516882016, 343000872176113087275804, 828727296168156577724926, 828126984331838122085771, 832117047490299775262927, 823177311273061066067390, 878780609131450008141812, 471770800869204789956389, 830515854662735909102072, 822712108990727105713088, 513858380258243092041718, 843477503444050778491967, 840824378853093871624026, 867988812570330816564572, 363030775778381266191023, 468823050875924697296793, 808814647469716395984835, 351192451789231250000334, 338968295266629159092963, 496495256490355666397406, 492418850388657534506347, 839571602730287051797866, 857429204401701225563250, 866946931420778930232295, 410497383184335427793605, 838972444659775720279112, 840270867635885557613800, 338968853698206655033552, 841111113220084155477547, 494674703363319991672414, 337890241596022699565374, 838797092528997963902641, 494944072659092005255567, 838789688589806329012030, 839571530672690329515394, 494473194310754225602413, 337795359766802319987936, 842242957831693585041687, 329714280845809667380540, 840729352084446570055556, 839881361128397908374805, 838182026909985393699729, 836725508742671090789905, 339657994528637361936823, 493767101946459413307846, 841379743926333592515012, 494469195107915549931950, 839319365131076605488729, 840971681786885256103057, 338738827849649752060868, 840989841131152978695130, 840483546455202026777515, 840888456080365812267724, 840730973380355373106667, 847745474676012890920329, 488203228930416149382648, 842776256896359830559915, 844700391987744388618222, 334573754883721904331572, 489729102528311707852680, 843148290273760437082084, 845348423947858135630264, 842291435431732175057436, 844521329711660579367706, 846131257642267552672271, 847291079506961931522171, 846187427453343851490182, 477346689570173059297144, 337161811427680680842802, 844258228610280064261045, 841394299559136192581973, 340464391088726734392606, 490909513978813585447674, 859868624413284626331032, 336505943198332948846927, 494149277423042223057847, 336049818627396139257833, 335910819531060803298158, 827205150536119616125264, 855808791510032664484056, 857133876631639991093635, 834726251974260584393442, 853423559124475706934071, 855049304496321100340911, 506152919630077237712894, 329330213820069491739055, 514342841568364786585160, 831440389686573383557226, 330094204390138644459053, 833090112203344604474860, 849498599935029203355022, 502109804133640044517890, 836171637190437999537451, 502291623407872352001935, 327690164975755657723642, 844509583424203051070543, 351648612334914391930952, 851405694376625411513043, 330673403468471373058072, 515822220061544609193639, 847444795539932154395930, 329522121198158165863622, 864306686892251068717826, 826934737268603405940477, 507626857710694349157986, 829857141071114691535589, 842311557564668351382614, 320403070595455368966552, 502321545363136354230306, 330518101325865770577338, 504270919418913914816851, 828298859545215818672746, 863287684342459228077080, 829715782070733722074668, 858306450979476197011944, 515544510099003933674701, 320576188969180839646770, 874073679466213820288087, 842388839338233049383003, 847369135067533030942333, 842070379918480233506113, 325976004866783069820394, 834584263328542446905711, 516975357722518741877335, 840764913385229537749759, 321420667919881374757278, 841920194761601715295418, 842980197955665377121089, 496949273397934604961729, 508919048540611013635724, 320708720900270705431788, 855679735511854354548539, 842789713745235928940949, 847844895326786587696116, 831059602183224796875901, 833680769198796598161440, 515790748913650871758349, 496300322743269210757284, 843458929730821223237902, 330696281727013583711585, 844459575531778823464388, 843740945150627235022767, 842790074057754809284362, 840817136225039189154786, 849333642193636077003612, 354717112986638934096574, 816175133503917148567853, 840237090752020572678551, 517577219053631435736235, 504173281471863539142553, 324389675112097799869113, 842079063677396238961701, 347400817042656371155499, 343068390301245736464856, 466098318879633330031240, 871648221532537193487344, 821285871353886124707494, 459047447405057013539772, 859943311991229190592427, 357083340127926812750715, 876806301369688836150964, 484464556643953964906277, 861015816476290025854417, 333887874553388469813135, 828695716741802189528928, 443946229356727607219977, 825361990013028984066447, 334954200845422972795241, 492410185361261461579658, 838272351087778712728407, 841645816582634563965418, 335592234821874781309637, 840646612766783116344023, 816830424415965645068028, 357053363983029970557134, 336822221940118646806202, 488510626529912437375170, 840292071382670899680465, 841884363232211485696224, 334524359303621885850230, 490609358016581685266288, 842162308213622459295058, 840910036472410619162331, 840346582128703461241446, 335575499450664048934081, 490173499644157289903139, 334808248214318361063282, 840720543843677771436897, 840585471062546263181835, 491754227074936387728811, 841733402571716868562503, 333875642803376849452222, 842023092940747450066497, 479701369513250033032626, 835710270408419126791029, 839927026746734756408678, 836346107480702043370432, 334939807295453823478402, 489767022721670418102505, 330561029476354346366664, 844066214008698582376190, 837043498095348684093885, 345074635836703947055169, 339260578830422713281937, 497920843839352515877191, 842964560616381770628594, 823175672840351662344675, 828351191422366571069181, 842240112441983982806374, 844311911488579258737567, 481286528540811484882139, 844976264509418555851171, 489677815459260235062517, 840300609390003148358945, 487645232863597747669803, 336370258682768163845973, 337267483841254740981419, 844690629032781646566410, 333003601804263767197528, 842109759382329418442078, 491533568720882371633860, 334025270398750058362089, 491570624324091333656951, 491031381326108222876332, 840671490645553467332504, 841653995934137736197311, 840795302775221175844457, 844145099051016850082990, 486940041213124992556785, 850837808345906153544390, 333166704163726428547861, 844232161750488736759109, 490018377658847691099735, 843352609633681396597097, 843402365406918056440346, 842426237211890042403300, 333997960583933745870604, 488929875647094215265346, 843281235694282028320819, 332015421981632922697787, 844162590136165684699190, 332738429875527137560750, 332985695501829553762657, 490189010053948402286566, 489552885600807417922415, 843261870214640405295258, 332539118551012090407089, 489086672968897610775659, 844257707060200510389482, 843507550591139889701667, 334022171915257975734222, 487696123541995958449204, 488392073800616456060948, 333518291182172553645874, 844197358830163693959513, 842004645307679404505957, 844992891709274652047474, 334637723739913835779127, 473908479396344925810362, 331387295888541704945464, 488016941940263724826637, 842199526048727482327651, 843384008747243578330368, 842771050823842472692145, 485472516288138158611715, 329960915885169646480774, 330869309945133292245879, 847177318537751566107044, 484222497174459518176319, 844750797088210788455136, 844875131637196208522836, 330516407869045747232324, 330865310751301431363476, 484590513331992406314564, 486509857410180921192022, 838336266130827252598008, 848868455402902085073015, 848673126113220430914802, 840263571751123578066849, 332469024633770442572630, 847638846583655503613580, 483561963237450244513052, 847246222770951997215204, 483657223377716901915865, 330037855388336510913857, 847441120543983878678761, 846549120511854436798675, 846877378876749352407997, 847967664317184948123504, 484460017026281757556531, 847291169606617155119968, 845737048533007308802034, 330496339837314000962494, 330140195184166625801279, 329766180241112585955400, 847446074509890406674433, 846568340960155227770883, 846484844226288359670852, 485729419626869811099414, 848326240921371210199986, 847844282772291186261573, 331268220798290577395539, 846315436815145511847171, 329506016303296745243094, 847328405379210171967187, 847587757739382191882134, 847177480744181960901929, 847381818063742342113378, 482445322686536269392424, 847223381453373161013520, 328756383080936195630261, 843400617060235742114790, 479934601970171640033247, 847523446297265878042960, 326383346418912987582057, 848417249666488330104831, 847234514339015556099690, 478111292606790776746305, 328323352969500574778491, 475928740162059166606570, 846935907689218147511328, 835547528199580849734895, 466909705031511478096739, 845137566561006875047144, 847341032458407717908469, 311319633806763199695310, 321321552653751793792056, 325502244145201269047967, 325074906581092028558569, 895222385835780510077782, 921343388742644404820487, 461034795793268185628630, 856092535356968418340084, 825970949583859506619663, 865586862831837844076772, 863348339680706228393550, 330220809494262538364249, 328022836785016047499365, 479529187921377493365929, 816342450174352571247605, 355385861365211496924553, 323412303711314409864274, 856311483342390851970791, 860508892201754772062262, 500367883704201104212797, 833912307359659833600997, 500554404815406151683503, 497978471926360429384438, 324862120502185028175645, 854483778526730534845223, 855330149001271080220931, 497169535373431865909519, 498176612311234799165434, 325674425763125201089909, 498414060090135738847496, 854368558429283171277172, 835987926333301157755950, 855410817452286850911732, 496368381058563774997601, 833975321705366374116465, 835734571814850023766417, 314005995584816533486946, 319667092286589078430275, 839937384986679018725372, 857662599256093102826019, 840855272625654775892447, 491242059732136617769740, 860659708761750235600724, 492313484095001423931056, 859280832655423346222517, 321143786579434466161319, 483791502653473487770691, 839791522377337043815394, 856305430546719649946423, 323146519252235127202055, 489736848608926262162673, 321889294386953294048973, 855155445367349930708150, 846033277186096070309835, 303487333064844178103070, 838191771800078929079387, 832736867780967691210026, 866504066029242281108062, 859934142838054172844313, 491776276680822649715082, 320894773499149554650821, 491439641609900720910447, 321426648609072550366230, 321724516695533932035238, 902156937395437341285865, 474171165360718905842498, 843894193524719641271577, 866707142512894667700318, 482662378176073916941283, 320006915872445911809175, 321545561655694151480916, 494333618697450833442604, 827671706264561257279734, 871300686988607149536179, 328371127100240528711899, 454920546877391417341851, 802609913143420820963015, 335478708099930154788652, 506318579990719548238474, 850748600210312885388231, 862244596655819515964863, 325100306857998386298564, 502859869512648539107644, 856905543257176617846022, 323928524305547292008333, 859048644156075093989143, 832173162250821743667275, 834058369038400045985265, 322651699778909095278259, 832826832706202067033748, 323095970876749933879800, 323106797526798831387697, 858339597442102742640179, 501160877556488855236883, 493753284854057714970477, 862536393787376165833187, 859907030121264108826538, 831738546836246542705206, 318011046679752708911960, 497412693752551473757260, 836309862580734717414191, 321857499018239638299148, 834186163188882374342971, 492974774611596633321897, 493794627895207847414341, 860991352881756433141448, 318676732678065614639788, 472250847587158657881194, 787978132647088107553012, 316550349115589675393035, 819110994095983384217718, 317803899044727430754700, 470573527956542652049235, 894673053731667203494145, 499623997161756167210728, 313773087324511093655497, 503725929750739802617526, 505715764151777229611641, 823269059409157223236656, 875320960135954895676872, 866095786716318147049790, 852029441880737079299096, 507159978501929840505670, 844787672690976085499905, 512038403672994076069613, 826543968155061834504184, 846623176673243505816428, 854167732929338144312011, 499623997161756167210728, 315165078009864929915405, 315420882416393583684835, 845756883326612247858541, 846406554609345099501384, 504173029112195385559206, 859506966441964985605281, 501058213479130130846919, 314336829891545825136978, 845242013847426313104036, 494071851469273040065523, 853546830665334181674803, 846513217885457180387387, 314207306386218678200476, 313631079818082153168196, 500274569144707706750493, 485963426617107169004233, 488655642424603932222638, 872014183113403765403999, 867025529325559226207202, 847764173744513205475877, 861658804356615747517352, 312333989093678866516112, 857593729253564064644667, 839327544568232833471576, 317584753907911901346910, 499960019737264801135310, 882788001337161127265605, 863726640867529143230822, 849224241112453147914652, 471102340463052644964296, 831969544447693313030313, 310762358836541778533824, 320014067528778977053092, 478805099167256449319228, 319594151966575444084022, 295375486816905392487732, 466518613184148588432092, 872056859080155978855214, 314011202001837242131965, 868213794377681250902937, 866887771553036146061660, 863379558559645413175253, 883409371839607399744645, 861705839759926289460746, 459565523627821543292004, 869410057502627911736859, 305448796115060657157414, 456484412954584208717014, 304768860655194133746193, 871539540672334792443066, 851733214052164726185898, 424557026258630590754199, 451982254496101468149277, 302983201449136018536419, 874236907429410157638216, 301406491153055975120457, 951013462534526245311790, 280030912074456524301168, 853347663322127443613593, 323706118729060653088378, 479481467854483404701511, 854996971684989198220891, 812581621655002142011258, 928133627792510928348575, 469947779828258272500023, 312229631800765072998163, 821285780948001480016950, 329254805537582893549196, 788216101447156535882282, 567684484165883434931659, 946556810331306736594984, 267032460717547981353368, 574293498513082023241140, 577519174755843524467866, 943700735215406271190103, 770092049411335904916412, 264567460525406476999680, 278560324769916958024054, 485801765452828602563186, 944883038959287644288430, 285273624441209054044984, 797477141404620999414505, 272558647720087152101680, 797893941947271738872053, 579434339543790301808693, 796228042604302467235315, 922808175405905915063696, 574296272895337082037843, 253238349597748262323381, 804160412733170723860288, 937445990955025595455735, 257312828226231094324800, 633367613088122121100908, 503682533122202625439606, 494610626037464191023127, 945586030981526505449873, 247009042766525548978779, 255622933581992575716439]

private def directSupportCoeff (j : Fin 603) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 603) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 603) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^127 ≤ (100000000:ℕ)^40 * (directSupportUpper j i)^87) ∧
  directSupportUpper j 0 + directSupportUpper j 1 + directSupportUpper j 2 ≤ 100000000

private theorem supportThrough64 : ∀ j : Fin 64,directSupportValid (supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,directSupportValid (supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,directSupportValid (supportIndex 128 (by decide) j) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,directSupportValid (supportIndex 192 (by decide) j) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,directSupportValid (supportIndex 256 (by decide) j) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,directSupportValid (supportIndex 320 (by decide) j) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,directSupportValid (supportIndex 384 (by decide) j) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,directSupportValid (supportIndex 448 (by decide) j) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,directSupportValid (supportIndex 512 (by decide) j) := by
  decide +kernel

private theorem supportThrough603 : ∀ j : Fin 27,directSupportValid (supportIndex 576 (by decide) j) := by
  decide +kernel

private theorem support_checked : ∀ j,directSupportValid j := by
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
  by_cases h603 : j.val<603
  · let offset : Fin 27 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough603 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357842633828258011071240930030109853818097121193793682141974542362156643985269987012314139678247576895669445164075483129343716811048797420199208133884826380544098964439211139005019184670993966938944521121899177499371838450688467586120302540964096 (-104904661436646687134577/27125000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.checkList model ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 603 74 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3354978461160022177598504326598021431092723391591649424701667724815024405969857213697233554937857959370032982832253931424296723468337850821439751518583007209969775985398651144423597989390207118030129967566572012550801365160956864708001071782121601 (-20963035997006611590389/5425000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357747484387932529627466684025784015074294082032147592787378073948785742603284622283732497151268233006560091291933276792941932131556616887826586067269545284507104515963197375127558115497575654668558945006939392658387762262029167712474833087058049 (-104901688328793882490841/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356100693198462233057158334692971744956457908045171582958640048762411014621796827179137036074291706137255100789631965278966063063249840629714024751949465471458821903050230900912594390334844044400375650961774628544302137960726844298292027247456385 (-26212560235857128247993/6781250000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 603 74 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357664082113659188581234164708993173167513382494449095200520547680007026672450119830345036844848792091398448666791710584859921461998218548623106508892196701398578538571999724487434552665913342830414066348839315912852927938899707619925913013653633 (-104899084479366238678157/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356797526753629588858769190666791546960895246065352738230253068625330306028504980883583563071421541233593678822974700698165085611583311474556650298871324708401325679424301952395317625687682487011850461500152036494959404167262184863194883897561217 (-104872012052411287188171/27125000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.checkList model (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.checkList model ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 603 74 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357895925849858432790692341948657188915856758347821800048460154641117631749995415374689173986804639927217507599826739367745795824941713484979824850741935763219605770205036407973209513539534959765794270114848121413463117103865222966355082324525185 (-104906326605372472872029/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357894493268632987708727220568867815714892345334456278150071920251906621900778822911584936243735077052803019284281608340473832680915273660092514797505001551453777600385266569244782138168330749628537733603802675992321462312335723111116099987206273 (-6556642689820757371209/1695312500000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.checkList model ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3346949546656481753123048764068352380256102666482098523322180647830494640701926116094372211976465513734461030094083948173713015500499666823466936979221463036662892594952464875098585939891154767335800053062311627138632034050189478364531647021723777 (-52282171477203089489383/13562500000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.checkList model (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357830834568343501132186801714984044428956295000555850831600522393973470620700015206151621257893076709407396904448402469496810594708608884366134128178509261623881631078846449906423338781104005811891877101750100829043404504245362841923181877276803 (-3278259167458573730401/847656250000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357881365615217522268830325951410210648881060194925019353023766741431902190113498665575098655049602535054201788679859420095804112371253693072522485417259490334023073346348611638334120737180791987631023246903439183072255352593980389057285368467584 (-52452935307364505461591/13562500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 603 74 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357894024423867631815172927766455210221080162183942042306315666309709261125224216229406245202938842927339113778739511968419243696141130732712310299949636365147170848142799567594089657996038089433830537849322633492499495373982488859063974017294465 (-104906268638842677034527/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357895248629642962379886970962273734591331322479052766048248703840639279068953133498949787651527101742941758566942625130190801501707471274310671644311612094323771645864139902379577873747430249818453231031696548910958426198095521769891677193531520 (-104906308343205639052197/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357898895200035241598960503014080312017420529757626468448409888993071017569089604791694277737214282348813409051013415472289746977642798211477968919494767444922211958860414094613371953192151015574901661879276337260679271134422648973604476158296342 (-52453209327288156963367/13562500000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.checkList model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 603 74 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3357859590380585272321562311745152562532914943357507900042005839752063680854801436563223780512947462473855019688846762991488112712678760453269670563491913341139606443872508112380692683400919512905668117254381404708032065759164332959260115856605456 (-104905190792894720857617/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357873238972627882905733506052104950578947209442114501796588416636002201557926994063468126903515586840001419787071402323960399113684124631122447109910459683499964093031288705219904377248299230978518354746870253064176297393828260168569137039675520 (-20981123380935274047777/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902593864290992905942619672978539185572847531518405749252073772850941270699691101644986246761865303479247252340351979799280517239803133729846391920279677948418503307713874732798020364914731499580486286983844157639401122650332315981271947100438 (-52453266768354833295209/13562500000000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.checkList model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 603 74 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357868602618842475121101309034922617526670449486565189915809858857644697493212536944718338684015013206382238394093354889125249751092048393034545644536948014243089065078483528103002536534912331211857990507186449375694954165123444651391881971159168 (-20981094303077095329141/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357870243575519441429334647537006723300795256932133291730928787253033587438976863318762565661044482251587304877242646606605740886814305686247299418125612762903679882917233786253154057536688376146671916345342766845254273021302818292965730534408320 (-2622638107778007177431/678125000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 603 74 4 :=
  .split 0 false packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree8 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357639780326683034642040057781112632828728418046241523870395309759734850794452895764878048624560815498380981640831608430196252338210686873354388883459809557950790385988652559072361596364821912221418861491862977811772862840434373840589650422149251 (-13112290502382132825143/3390625000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 603 74 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 603 74 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357827578701921055620872934930479768825697657304879643483881758946541825923238760379349405828591353665880480929459181856060990360678367525048377443141803257916935666890582689732255965663893543316737274530998603497945165793865292829463149929767043 (-104904190762854818008417/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357897827275849018365856308069152797727666732082824708741959434597595161389806229341207865577760496441647455181417420944258839469259729795120181775423335211138953712737336419127947891588845071960893256461222211728246007293915104572074634334519568 (-13113298022019401712781/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357838414225375212984353055354292660669498262667751425513214946476141541390753257752454534114259084891591006973798595932970217051969152242585733546057783093572200863836821503152967840000432718442859831496272402651114035636917338802316350729310336 (-52452265078244048092461/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356849620616386855617104257373964544626580235769169299330903672829820200952972946886164247899868679480260494505600018657639137051384580866630141091081536592834602755820461521051089160999191050763112996200564049414048045957029422476549974772760838 (-6554602355662993201739/1695312500000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 603 74 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357885454983444156987711624216363099255942154679161936733540592629319816951836672741477463614152005114090749010255845152186262800316073599365874672644725336808298595199923629219245806873762740717542702874483525567909087919482549165447027107508352 (-26226499516675907509533/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357822265127919839187137373880187927651589639831729538363816484124832363745866870016226692142676343653713140949084179310066556065699697928055019643288200886703766815268068277050971064400468866144271437725666507375051892542647846152476856528871554 (-1639125421199335883333/423828125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357292157980506633551200430624198975472159088782298849217641316504812877000856395519530473028415882841750909055409628432029732334860803353379424043766447598356921132682970421086097575273282829669128090317507266592134769528359618070974461691785346 (-2097749268295097282189/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357732950200223500127076873794980383243986108019218436182997780858899769870955209273067349681787996033900831194437916995469245261252851043224639720122286792468623437879733477678399473674946609281697104953537518022627533315064614793367984443744386 (-13112654404437782520307/3390625000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 603 74 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357802208990758563100455773109571328569744312236946838683290905665042235639500478108288647567850891547427970400124334333894957380356023523099289156333596405034204717213436088048376349658856039565207354043729807738154164411722571540538642350915714 (-41961359308465044093/10850000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357810049117103575029216857344307637206294092997029688327373536843632790864582589700055803539706924670458137928001768788244550726488569491341714740874528442329427172843303297634380630265713098447410376188161605357758511880351291737320628730806401 (-26225911036729843619247/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357295544081585204921554737556929932584154648313580186435555895439414891940036059331796562434556456251095978873892919872129886509832585667710997861272553272581702055827760857204657865427053746996340180304372841848696022238723941747098469282979970 (-104887568571788042366559/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357496991048866661620164453879262774401995687250209173689290615627151416107524531672372260844856028641880522789313332013381060303837587504305808965687784534674872655684506882678186288547016270996224766337146658021167535786523337458959930304282754 (-6555866400210483237687/1695312500000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357581721716640265763605551953952562466608809795084211266574216193612082301998207498897901214579754698135065309229470462296659229990433580411727227069069090789713455005288864430870237985153510829555053386034276470652971207031911575257639064781086 (-104896509541509645659247/27125000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357899311950937370909036856983540528141580756933919204399454950975366830546648640894874311683017946714553220989603804737859322743334353537961603302078866171495372927435089470928908649784789000598722641983394999443762662262612546815403441633144963 (-104906431388549285400033/27125000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357895404911230937013502293396640863078548754501091299441210678196848751793032452079926589396414021932389642069688267663265133954941127174170790062328791816956761063689364926514389866917795373106127477077407900435378959276556749659015459968991520 (-6556644353389736174269/1695312500000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 603 74 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357889961102572413604694533781474110059013687613587823328701233922459977578222573000907596437413974437586124176726769993062887730394801104001127762689438134536509893838294442745355913964299567831058591092870161564341557611159611634753509068718356 (-4196245568083758724371/1085000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357889388070082694392053836019842037760345023830402105525130568368360291531764114012978663282621200811848779035899957537691269975524632035050678354424787710625339672486237678924832859518314000343389691259170315762447275372075481078293691134984470 (-104906122103439029404901/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357895483052024922938543301054907330922481414983902161210323800958395213171602265028021669760457660915024480197925456307900176891595698766224212744242792475555475145026675598424660497717104255317512512204765215261617218456166289206559151669723429 (-26226578630002180297431/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900041265016149702496052360208380607412302396283361181448977575292900028840825983980878346772909666343381502850631081801037480975600099811501821946986588966869826250318188060929701651311129848963559097263943153231653837709444634751087856140583 (-104906454723237367796857/27125000000000000000000:ℚ) true))))

private theorem packedTree29OK : packedTree29.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357778063485370928961001255871587405711255310988156305437468685916749553754389384920918246660766461299266928928231570452472749892588061176839183910788667428376166339720366535212414700529767989699194116317190499235088028946067556046158365800612112 (-52451323303824073443207/13562500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357848338106229738924300370733533625847203418227742407944534936859389079374643603922401967576507645858594250656912525589537944013332044961926839091358580497334054653072249609428964787056682963945852510317569530378417949882457779430317674242986113 (-3278276206881384859959/847656250000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357891081120621894539606712768524729350967536720718179366823097328760751911805402431664130003523225808471165310638306037178559539801518033746607331382080930991381398153130459485519160468643434965843981790559254952591682929645700034644187483029782 (-104906174827981221528801/27125000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.checkList model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 603 74 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357887564784886323483607426382044602720082663510064712162977112006152851206638367152129148773191488000009023310552464638191064137813106003258954983744760025842852146688482570403569461846472671618942543602801511282122768492943246646101613172420739 (-104906065647007708947271/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357898400308339312734008087518139053385346889474314486556951440802097313757332403133008116560904042360073825264207963268564101070241712254088006198469286628882058011574986638483918951673786626009780771749681222803573698437514057723636294638453031 (-104906403530839640820393/27125000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357900588250574810143899873285264436414984731483424927897114169366743088118859998571839897876172611936860418818272429670385358870646234870839328116528915839322769607382587541163877286831735827072710809948279626638213916555914987749579235824951427 (-10490647169359658660887/2712500000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.checkList model (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 603 74 4 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357899624514114071381137282717657426499160305562487121494099470603050551595968440372590639748289540662079634680092888508529350654019471484745694261915158032128081174397665730563011016426907840674118269582640296224647087200231733210487677821829248 (-52453221360344606441991/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357902072925663821785740148403464458750226595004414385672367828375594602446116575962456541748767862315418868496025836882935508202748328023465833932883563829238418130749129920609667163271927520045668377040850153846902427336965760662322440990703919 (-104906518631477462172387/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357901734315555844001377945606598070391921108306826486726884147802657356433368060787152902421824617205106609614894751929238950802324669450770561098813573924691696413123920790964805922975213150451652491823336289207393582095394939434601234259329319 (-26226626758109937983457/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357897228196427587675384432037520733605061350363566461774965523315187146342710626023832157146182065802855276862372208406311405166145412442314186900746267746312695225823331386614190387845922839933066215267503980151400512942990363661717083070017667 (-104906366596815693451761/27125000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.checkList model (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree34 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.checkList model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 603 74 4 :=
  .split 0 false packedTree32 packedTree39

private theorem packedTree40OK : packedTree40.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357845811553886021176514493409271399990132862582579866916783515213425611130301353061284780119386226372955335409183487303486811377517544502590846089862481025410555925173941370935847539899217462194924376736229264515643311992531931543136050209964304 (-104904760662437345074579/27125000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 603 74 4 :=
  .split 2 true packedTree31 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357902802239742293612692681796293938603362646135046824971280807376776271773246188584242258591598740085238828717222137866579375782980461048306439927906208816370472924765123752088738734236326452213153152870414613658634293459467004947197727767158912 (-104906540086349342863111/27125000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357894779784877446824552814540684886892278913996431711306680562215153707156506131075660512363399689194881261250737636881542406848566378289287431722158829980024598170815798689448731440092500915641952840930455477696122001145872241720919991116578944 (-104906289376948485385689/27125000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.checkList model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357899442185594426371411854512040562805765508999271856788445638998258748242587774568523281818571962624855149855226442743074270757339703488587303941928889137078331757278944296419519776620934128787636238475192057435399427697181669285484690525208855 (-52453217488168659856121/13562500000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.checkList model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 603 74 4 :=
  .split 0 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357890820651308391914651513271488483393865422803850061804926146248912936374215340994694332902908399183660701747028698052126349522012714939358480080227112845739186583319450204590722516867187946082209215910414963004056601853050872751904378371989632 (-5245308414760762409941/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357897150055633283203038040054247003676128181595059172117484423091849837159108408801450689718594228175018160617135044151853698570386728671706886618052180274831498652071672451364754773757134394324258117052167826178184478779279712261222440122847360 (-1049063655420458471977/271250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357874567366128343204405745845000816157515540985959366442181624188720899599472306462940606450837401896141865829435732347032114414792004369817961178337137558543302579259995279304211598256466271975708015017690633779432646177633425870950872188444800 (-5245282968098395567133/1356250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357890612275857433361747417796256034354234205289710541832964462991504168917186060305823695361238753996277977760494296291513855766346109656701080985969257455136922849792375806695154740563411105239872807134880318609583325790095729491176272920117377 (-10490616074360939767701/2712500000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 603 74 4 :=
  .split 2 true packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357834637420324822999941426309209886615910227643231490130674269631027257250226672384649965351965296327819020019166911254722071601321343796997120854045291737666278834864270061098576506657113464220914273680075337418668424426139374417113022764237079 (-20980882782910936523847/5425000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.checkList model (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.checkList model ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree44 packedTree51

private theorem packedTree52OK : packedTree52.checkList model (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 603 74 4 :=
  .split 0 false packedTree43 packedTree52

private theorem packedTree53OK : packedTree53.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357832397384226170738135329455487274724768663432447533602269070925114772410823143363406583168546562249092279152590970196924786509826505738871672382654292175075445197806017286595927404901809339951457433548181883997867746633972790503051538112790816 (-104904341497569223400499/27125000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree28 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree27 packedTree56

private theorem packedTree57OK : packedTree57.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357552783575878792568584734853500619556700187870105420796613936713163288580860978825904500709790521431168317509301442114507218372878488316483021068941393455315778323904415074004579983692162415389928806496591422579685020846032359969657095759487107 (-655597530359687850597/169531250000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357860215506938296185776802771336544183209382257312452724170478830059035160779230129020471820153122216333893255807960718343297279773401964314511004427019307815220063207239538638076133984520578327925256550333595077846633652446778197404857618399363 (-104905209408365052247787/27125000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 603 74 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357876546932912883171320475627692385765406362441718368175776695733671733740558413280613264069096645936721436544209001558637146494486723337243206684475943576311682943572292688259636105725154549292876218640804461736641798750065611750383992661426448 (-839245782983367269333/217000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357900458015918649767195766630200319348780824448473855760326141810176173463392693792530364905857021821618681311813390307418875868723482774649301609185265655981653650348036687348407533604406184508283579173323833764781724627643257617652603559428368 (-20981293710560213454479/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357826849387843065074804982258865126991847009191171359337391425478910986442879067945324252003421115856857483979397483521257623470981331248094559055984654442481894400901606946228180101390188620893799565266743835899316566340284375057593635077582976 (-20980833632169408705273/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357879281860707250095393322858804965432952743047775531709583391482148116921672810534504542980773753170935330398144103920323417365087634126424167495707864080131395545535595329459016300287889581737282139540018503142299851448265422754698794348396823 (-104905806402605439118197/27125000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357902229207251663275945858574411032703992503721660812068268122304885789364604139115984658535809945434127559567881685844467478304600465556479560951724015112879566553277108843135829649453320450395295606023124866266138614451589837251972090791543072 (-52453261269443676178083/13562500000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.checkList model ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357757798972758746111558153437256977772208566369277167722497768207419776023962983023631842717283454111528342928976521146878767559939461913973376283950054844474176278635980270816193912403179739591683057936011694392538514372379447620338190381265027 (-1049020097137417285763/271250000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree60 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357215397673733940767733392958217400514840013513825268293576809335478247906189632810968959836459683371702388512572132872354796508824508888666141227967723983276380947112554351520337672531173855517375295973631072481976134073722923762407631398281347 (-419540260683437408563/108500000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree59 packedTree68

private theorem packedTree69OK : packedTree69.checkList model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357820702312037549583931851181275722212471056222867904679673718059905722010416777821395120868591108141070201895835197941814751340821887139291625836391777541516510958868714117472301011745943519604430308458078874787952190068372610979842525153382530 (-104903977904123841243873/27125000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 603 74 4 :=
  .split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357810101210966827796734484195483993819600554363421820823747709462157501535265870316769144988851908054944220434621008630678363757244215690379513366088745366280551387008654670489130134878783941592380033697262052642000784887162792779261038949425282 (-10490364382210237739091/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357856152185643761302354609808134457619668342145179754233756683501802118708629088441654679282446981085295749906440408882244994354025140066899532645000035573846009508153478216239801599650664048723990879463296766823822461149354077379497735492427906 (-104905082957219028621559/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357896446788485777925325140080489220568401106816718560584176388301314207834059472827189852974114496912688237583639019284233012009652539372342295804510480043753903660290113416385014454451728605182665132959264589864881790587010206200344399748890754 (-104906343263383506713269/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357896993774045083897027680139912280331143270754919227728118028789382992334725883765209360728054068576628644215535142145303597347806111007885135665653265177849863090819839023955134792544167225713754916718526807258682340830419913081225902542299266 (-52453180186275152774673/13562500000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357737612600940374865965258492657720481674520569588294607075418678107335397426215412719409464051772756857122884737177992998326259554863422425419532977777798876068431888339502277043695020346009618488847365731490336507366465987134075784070535659650 (-104901380847885022547911/27125000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357241158088866953177360214023680164667848478916802679017758632727460371195931781261339647414861429796420096964431794013153389459167328938588622843391229359492405617034816397317634076958576273962400973562487972178505182685063214008225108375113858 (-52442934676903664922981/13562500000000000000000:ℚ) true)

private theorem packedTree75OK : packedTree75.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 603 74 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357891419730730258196808622674480536701616675695283930185305022767462322914453808130927594125804669654023636139614929668368856380425938527002348921236286254335036787535500392671505099638751035120045926929980675983171788040147498130570564689494146 (-26226546495708490911543/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357859746662173495968778693503312509427713363247189936426781317917162387875272277970554978855059119891809546744404212894285939947219812096049341089249297522968869490203332181048516859695091318901390521148489618491909528066437518700114862010609794 (-52452598250357960591217/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357893008593544354898362170570570161012296498374901425854653004017773363146576604513683837379671679736510923622371655728330230241297718195375290602455454945943847497529716041254646913940799750121651557565705010809662863118960295257372176845656192 (-104906237189970912236669/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357842790109846077476180360495456971932548143276074439508248935407407793270667866588320743244898728813029038163560060818709453763186856807523532462351732663105700259715486679489394401878898118934203109449195426188848542392190457663445531778740354 (-104904666602888187633019/27125000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357534160019943253303647496206589108795791650849871213468153045878387486602797370568267697859853549880469599081486373516837663695212952749038935537382079862845754961104788044350826177799835312769231669200025945558105020124856307366955004127240321 (-52447511689926040868237/13562500000000000000000:ℚ) true)

private theorem packedTree78OK : packedTree78.checkList model ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357527387817784809620787497613409250228561642987180184896389787996415315674509172127041451698946625507908991292544613017803277351755198460445596046185051131815476949282842171660620420037377459852493784960484931970084793684560986207554472414396546 (-104894813393933311197549/27125000000000000000000:ℚ) true)

private theorem packedTree80OK : packedTree80.checkList model (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.checkList model ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree76 packedTree81

private theorem packedTree82OK : packedTree82.checkList model (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree69 packedTree82

private theorem packedTree83OK : packedTree83.checkList model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3357455394099455100643016516489779891390348528631330143819691132810211438293939051057560683277164564535553243777516046260228409431529359795705420276341988483412987404575665878671157407676734758972167376560956095038757576224065167789540519342063903 (-52446281154569253360123/13562500000000000000000:ℚ) true)

private theorem packedTree84OK : packedTree84.checkList model ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 603 74 4 :=
  .split 2 true packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.checkList model (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree26 packedTree85

private theorem packedTree86OK : packedTree86.checkList model ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 603 74 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357681663792339065896919972605253060613023358260370684179994648754212605704176656602877324318309764953407380472583034805940833392524016562375413796289722765430206188625810196858825597018362309318742343646278373767703227936119499988992529065705600 (-104899632599849659145093/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3357807340236240269454591817839690557054637561302057337562068790378893677371695319079144321521419988519115415386798683186156158579330413218536027391563505515655365491399754696127198681907865328260370008683080010691735636078287603039815648540246144 (-13112944858862085465923/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357331150236779518435739435974449433211247997118252726716608864677997097251374693749456134016092870795707778832566978743134683184330138110786923023270318034727512030260235239717905821599689507271271640533524221530620863087285372388816720921264256 (-104888682909845995058901/27125000000000000000000:ℚ) true)))

private theorem packedTree87OK : packedTree87.checkList model ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 603 74 4 :=
  .split 0 false packedTree86 packedTree87

private theorem packedTree88OK : packedTree88.checkList model (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3352919581469214123563490456335395720188030496522765050630447552013661280789958615948546634738862425070178101212271413145080397450879704943967329746535377717181374460215169564350954579094925238779191291628841679526439321474721283782526363778490497 (-104750857519778638794621/27125000000000000000000:ℚ) true)

private theorem packedTree89OK : packedTree89.checkList model (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 603 74 4 :=
  .split 2 false packedTree88 packedTree89

private theorem packedTree90OK : packedTree90.checkList model ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 603 74 4 :=
  .split 0 false packedTree7 packedTree90

private theorem packedTree91OK : packedTree91.checkList model (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 603 74 4 :=
  .leaf (decodeClippedLeaf 16 3351430738871622234036042820682258628556171026569342277243281830097425037085087466649927459113305325006830456608152639224141639019425786029380450288907041571155746137392362977339436917600396051204632635556214074928731271942282610175552133712396612 (-52352171544741035563569/13562500000000000000000:ℚ) true)

private theorem packedTree92OK : packedTree92.checkList model (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree93 : ClippedChartTree 603 74 4 :=
  .split 2 true packedTree91 packedTree92

private theorem packedTree93OK : packedTree93.checkList model ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree91OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 603 74 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3357741233124402215244313202193423576859518604249125606808937128055619731748885851412467681345213435476664512181854913925100711118475628355879522279417429289747132820497067680987275563732369632194453759012514125577112714551731914684848221559537988 (-26225373036539932368509/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347296205266197519866340500381311102595488127063375659199993940112321760838267872538098861057155962950776049439127835373623471861715609320276910036345171240622775565245523898259594535574120797363617965743829504647751771092049936463227672530919748 (-83660139369717677240447/21700000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.checkList model ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 603 74 4 :=
  .split 1 true packedTree93 packedTree94

private theorem packedTree95OK : packedTree95.checkList model (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 603 74 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3357164501969820538035528732426153007105343642104095305483592959996768055163471693134792812503699385405331255622426654233810776715363839882252422741416752476229707104272904040394855850703990462930967572484100184619454183116678765499490323116597378 (-104883475392356784847593/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349297104487758085081473736197408433759189481514130891582873202850380385390602254302977651010168429878403081059671464233038319272438921301496234182035915549352981926213937894435830699472072187939805978725108050442771033853445205710736048168509570 (-104637683849351956629951/27125000000000000000000:ℚ) true))

private theorem packedTree96OK : packedTree96.checkList model (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 603 74 4 :=
  .split 0 true packedTree95 packedTree96

private theorem packedTree97OK : packedTree97.checkList model ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 603 74 4 :=
  .split 1 false packedTree0 packedTree97

private theorem packedTree98OK : packedTree98.checkList model (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree97OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree=packedTree98 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree98OK

private theorem numeric310Positive0BoxG6S2Grouped4Support16DirectSharedCaps (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (63/20:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^127 * (100000000:ℕ)^87 ≤
            (directSupportUpper j i)^87 * (100000000:ℕ)^127 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^87) (h.1 i).2
        convert H using 1
        rw [show (127:ℕ)=40+87 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (127/40:ℝ)) (m := 127) (n := 87) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0BoxG6S2Grouped4Support16DirectSharedCaps (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG6S2Grouped4Support16DirectSharedCaps p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0BoxG6S2Grouped4Support16DirectSharedCaps p K hL hU X ordered failure cut tails hEscape

#print axioms solution
