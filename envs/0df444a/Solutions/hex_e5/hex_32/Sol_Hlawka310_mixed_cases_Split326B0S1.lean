-- Prove2me | solution 1 for Hlawka310.mixed_cases_Split326B0S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T19:30:52.161326+00:00
-- url     : https://prove2.me/submissions/37bfac95-39ff-4894-b119-1d8581f76b9e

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

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩








end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false





private theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩







private theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

private theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩


private theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)


private theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

private theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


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










end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem smallRow310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} (i : Fin 3)
    (h : (19/500:ℝ)*lpNorm p (pair X i)≤lpNorm p (X i)) :
    (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
  exact sub_nonpos.mpr h


private theorem receiver310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} {a b : ℚ}
    (receiver larger minority : Fin 3)
    (h : lpNorm p (X receiver)≤(a:ℝ)*lpNorm p (X larger)+(b:ℝ)*lpNorm p (X minority)) :
    (receiver310Rule a b receiver larger minority).eval (chartPoint p X)≤
      (receiver310Rule a b receiver larger minority).bound := by
  simp only [receiver310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,Rat.cast_zero]
  linarith only [h]


private theorem smallRow310Rule.zero_lt_from_cut {p K : ℝ}
    (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤(401523/500000)*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hFail : hlawkaDeficit p K x y z<0)
    (cut : SmallRowCutAt p K) :
    (19/500:ℝ)*lpNorm p (y+z)<lpNorm p x := by
  by_contra! h
  exact (not_lt_of_ge (cut x y z hPair hyMax hzMax hCap h).le) hFail

private theorem smallRow310Rule.sound_of_cut {p K : ℝ} {X : Matrix3}
    (hPair : ∀ i,pair X i≠0) (hMaximum : ∀ i,lpNorm p (X i)≤lpNorm p (total X))
    (hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)))
    (hFail : tripleDeficit p K X<0)
    (cut : SmallRowCutAt p K)
    (i : Fin 3) : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  apply smallRow310Rule.sound_of_norm_compare
  have normCompare (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
      (s : x+y+z=total X) (hY : lpNorm p y≤lpNorm p (total X)) (hZ : lpNorm p z≤lpNorm p (total X))
      (hNorm : lpNorm p x+lpNorm p y+lpNorm p z=∑ i,lpNorm p (X i))
      (hDel : hlawkaDeficit p K x y z=tripleDeficit p K X) :
      (19/500:ℝ)*lpNorm p (y+z)≤lpNorm p x :=
    (smallRow310Rule.zero_lt_from_cut x y z hPair
      (by rwa [s]) (by rwa [s]) (by rwa [s,hNorm]) (by rwa [hDel]) cut).le
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases iCases with rfl | rfl | rfl
  · rw [pair0]
    exact normCompare (X 0) (X 1) (X 2) (by simpa only [pair0] using hPair 0)
      (total_eq X).symm (hMaximum 1) (hMaximum 2) (by rw [Fin.sum_univ_three]) rfl
  · rw [pair1]
    exact normCompare (X 1) (X 0) (X 2) (by simpa only [pair1] using hPair 1)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 2) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])
  · rw [pair2]
    exact normCompare (X 2) (X 0) (X 1) (by simpa only [pair2] using hPair 2)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 1) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])


end HlawkaSchatten.MiddlePrimal
end

section


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
private theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
private theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl




















end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate








end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000


private theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

private theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

private theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]








end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem signedNormPower_strictMono {p : ℝ} (hp : 2<p) :
    StrictMono (signedNormPower p) := by
  intro x y hxy
  have exponent : 0<p-1 := by linarith only [hp]
  by_cases hx : 0≤x
  · rw [signedNormPower_of_nonneg hp hx,signedNormPower_of_nonneg hp (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy exponent
  · by_cases hy : y≤0
    · rw [signedNormPower_of_nonpos hp (hxy.le.trans hy),signedNormPower_of_nonpos hp hy]
      exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) exponent)
    · have hx' := lt_of_not_ge hx
      have hy' := lt_of_not_ge hy
      rw [signedNormPower_of_nonpos hp hx'.le,signedNormPower_of_nonneg hp hy'.le]
      exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx') _)).trans
        (Real.rpow_pos_of_pos hy' _)

noncomputable def signedColumnGap (p a s : ℝ) : ℝ :=
  |a+s|^p-|s-a|^p

private theorem signedColumnGap_strictMono {p a : ℝ} (hp : 2<p) (ha : 0<a) :
    StrictMono (signedColumnGap p a) := by
  have hp₁ : 1<p := by linarith only [hp]
  apply strictMono_of_hasDerivAt_pos (f' := fun s => p*(signedNormPower p (a+s)-signedNormPower p (s-a)))
  · intro s
    have h₁ : HasDerivAt (fun x : ℝ => |a+x|^p) (p*signedNormPower p (a+s)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (a+s) hp₁).comp s ((hasDerivAt_id s).const_add a)
    have h₂ : HasDerivAt (fun x : ℝ => |x-a|^p) (p*signedNormPower p (s-a)) s := by
      simpa only [Function.comp_def,id_eq,mul_one,signedNormPower,mul_assoc] using
        (hasDerivAt_abs_rpow (s-a) hp₁).comp s ((hasDerivAt_id s).sub_const a)
    have hEq : signedColumnGap p a = (fun x : ℝ => |a+x|^p)-(fun x : ℝ => |x-a|^p) := by
      funext x
      rfl
    rw [hEq,mul_sub]
    exact h₁.sub h₂
  · intro s
    have hx := signedNormPower_strictMono hp (show s-a<a+s by linarith only [ha])
    exact mul_pos (by linarith only [hp]) (sub_pos.mpr hx)

/-- The minority flip exchanges a strictly larger power at the total, and a bounded power at the partner. -/
private theorem signedColumnGap_swap_bounds {p a b c : ℝ} (hp : 2<p) (ha : 0<a)
    (hb : 0≤b) (hc : 0≤c) (hbc : 0<b+c) :
    let δ := signedColumnGap p (a/2) ((b+c)/2)
    let ε := signedColumnGap p (a/2) (|b-c|/2)
    0<δ ∧ 0≤ε ∧ ε≤δ := by
  have mono := signedColumnGap_strictMono hp (show 0<a/2 by positivity)
  have zero : signedColumnGap p (a/2) 0=0 := by
    simp [signedColumnGap]
  have hb' : |b-c|/2≤(b+c)/2 := by
    have H : |b-c|≤b+c := abs_le.mpr ⟨by linarith only [hb],by linarith only [hc]⟩
    linarith only [H]
  exact ⟨zero ▸ mono (show 0<(b+c)/2 by positivity),
    zero ▸ mono.monotone (show 0≤|b-c|/2 by positivity),mono.monotone hb'⟩

private theorem rpow_root_tangent {p n u : ℝ} (hp : 1<p) (hn : 0<n) (hu : 0≤n^p+u) :
    (n^p+u)^(1/p:ℝ)≤n+(1/p)*n^(1-p)*u := by
  have hP : 0<p := zero_lt_one.trans hp
  have hN := Real.rpow_pos_of_pos hn p
  have hs : -1≤u/n^p := (le_div_iff₀ hN).mpr (by linarith only [hu])
  have he : n^p+u=n^p*(1+u/n^p) := by field_simp [hN.ne']
  have hRoot : (n^p)^(1/p:ℝ)=n := by
    rw [←Real.rpow_mul hn.le]
    have c : p*(1/p)=1 := by field_simp [hP.ne']
    rw [c,Real.rpow_one]
  have hBern := rpow_one_add_le_one_add_mul_self hs (one_div_nonneg.mpr hP.le)
    ((div_le_iff₀ hP).mpr (by linarith only [hp]))
  rw [he,Real.mul_rpow hN.le (by linarith only [hs]),hRoot,Real.rpow_sub hn 1 p,Real.rpow_one]
  calc
    _ ≤ n*(1+(1/p)*(u/n^p)) := mul_le_mul_of_nonneg_left hBern hn.le
    _ = _ := by ring

/-- A minimum under a single minority sign flip supplies the receiving row's reciprocal norm cut. -/
private theorem mixed_receiver_inverse_power {p C T I J H δ ε : ℝ} (hp : 1<p) (hC : 1<C)
    (hT : 0<T) (hI : 0<I) (hJ : 0<J) (hH : 0<H) (hIT : I≤T)
    (hδ : 0<δ) (hε : 0≤ε) (hεδ : ε≤δ)
    (hI' : 0≤I^p-δ) (hH' : 0≤H^p-ε)
    (hFlip : C*(I+J+H)+T≤
      C*((I^p-δ)^(1/p:ℝ)+(J^p+ε)^(1/p:ℝ)+(H^p-ε)^(1/p:ℝ))+(T^p+δ)^(1/p:ℝ)) :
    H^(1-p)+((C-1)/C)*I^(1-p)≤J^(1-p) := by
  have cPos := zero_lt_one.trans hC
  have pPos := zero_lt_one.trans hp
  have e := rpow_root_tangent hp hI (show 0≤I^p+(-δ) by simpa only [←sub_eq_add_neg] using hI')
  rw [←sub_eq_add_neg] at e
  have f := rpow_root_tangent hp hJ (add_nonneg (Real.rpow_nonneg hJ.le _) hε)
  have g := rpow_root_tangent hp hH (show 0≤H^p+(-ε) by simpa only [←sub_eq_add_neg] using hH')
  rw [←sub_eq_add_neg] at g
  have t := rpow_root_tangent hp hT (add_nonneg (Real.rpow_nonneg hT.le _) hδ.le)
  have combined := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add e f) g) cPos.le) t
  have drop := hFlip.trans combined
  have hChange : 0≤(1/p)*((T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε) := by
    linarith only [drop]
  have hChange' : 0≤(T^(1-p)-C*I^(1-p))*δ+C*(J^(1-p)-H^(1-p))*ε :=
    nonneg_of_mul_nonneg_right hChange (one_div_pos.mpr pPos)
  have hIT' : T^(1-p)≤I^(1-p) := Real.rpow_le_rpow_of_nonpos hI hIT (by linarith only [hp])
  have lower : (C-1)*I^(1-p)*δ≤C*(J^(1-p)-H^(1-p))*ε := by
    have h := mul_le_mul_of_nonneg_right hIT' hδ.le
    linarith only [h,hChange']
  have hLeft : 0<(C-1)*I^(1-p)*δ :=
    mul_pos (mul_pos (sub_pos.mpr hC) (Real.rpow_pos_of_pos hI _)) hδ
  have hDiff : 0≤C*(J^(1-p)-H^(1-p)) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le hε)) (hLeft.trans_le lower)
  have e' := mul_le_mul_of_nonneg_left hεδ hDiff
  have target := le_of_mul_le_mul_right (lower.trans e') hδ
  have result : ((C-1)/C)*I^(1-p)≤J^(1-p)-H^(1-p) := by
    apply le_of_mul_le_mul_left ?_ cPos
    calc
      _ = (C-1)*I^(1-p) := by field_simp [cPos.ne']
      _ ≤ _ := target
  linarith only [result]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000










private noncomputable def pairOrbitFlipRow (P : PairSignMatrix) (i : Fin 3) : PairSignMatrix :=
  fun j => if j=i then -P j else P j

private theorem pairOrbitFlipRow_sameAbs (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitSameAbs (pairOrbitFlipRow P i) P := by
  intro j k
  by_cases h : j=i
  · simp [pairOrbitFlipRow,h]
  · simp [pairOrbitFlipRow,h]

private theorem pairOrbitFlipRow_cost (p C : ℝ) (P : PairSignMatrix) (i : Fin 3) :
    pairOrbitCost p C (pairOrbitFlipRow P i)-pairOrbitCost p C P =
      (C-1)*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)) := by
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have total : pairOrbitTotal (pairOrbitFlipRow P i)=pairOrbitRow P i := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row0 : pairOrbitRow (pairOrbitFlipRow P i) 0=
      if i=0 then pairOrbitTotal P else if i=1 then -pairOrbitRow P 2 else -pairOrbitRow P 1 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row1 : pairOrbitRow (pairOrbitFlipRow P i) 1=
      if i=0 then -pairOrbitRow P 2 else if i=1 then pairOrbitTotal P else -pairOrbitRow P 0 := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  have row2 : pairOrbitRow (pairOrbitFlipRow P i) 2=
      if i=0 then -pairOrbitRow P 1 else if i=1 then -pairOrbitRow P 0 else pairOrbitTotal P := by
    rcases iCases with rfl | rfl | rfl <;> ext k <;>
      norm_num [pairOrbitTotal,pairOrbitRow,pairOrbitFlipRow,smul_eq_mul,Fin.ext_iff] <;> ring
  unfold pairOrbitCost
  rw [total,row0,row1,row2]
  rcases iCases with rfl | rfl | rfl <;> norm_num [lpNorm_neg,Fin.ext_iff] <;> ring

private theorem pair_orbit_minimum_total_largest {p C : ℝ} (hC : 1<C) {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (i : Fin 3) : lpNorm p (pairOrbitRow P i)≤lpNorm p (pairOrbitTotal P) := by
  have h := sub_nonneg.mpr (minimal _ (pairOrbitFlipRow_sameAbs P i))
  rw [pairOrbitFlipRow_cost] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hC))





end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring





end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem inv_weighted_mean {A B x y : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    1/(A*x+B*y)≤A*(1/x)+B*(1/y) := by
  have hz : 0<A*x+B*y := by
    rcases lt_or_eq_of_le hA with hA' | hA'
    · exact add_pos_of_pos_of_nonneg (mul_pos hA' hx) (mul_nonneg hB hy.le)
    · have hB' : 0<B := by linarith only [hAB,hA']
      exact add_pos_of_nonneg_of_pos (mul_nonneg hA hx.le) (mul_pos hB' hy)
  have numerator : x*y≤(A*y+B*x)*(A*x+B*y) := by
    have eq : (A*y+B*x)*(A*x+B*y)=x*y*(A+B)^2+A*B*(x-y)^2 := by ring
    rw [eq,hAB]
    nlinarith only [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (x-y))]
  apply (div_le_iff₀ hz).mpr
  calc
    _ = (x*y)/(x*y) := (div_self (mul_ne_zero hx.ne' hy.ne')).symm
    _ ≤ ((A*y+B*x)*(A*x+B*y))/(x*y) := div_le_div_of_nonneg_right numerator (mul_nonneg hx.le hy.le)
    _ = _ := by field_simp [hx.ne',hy.ne']

private theorem inverse_power_weighted_mean {p A B x y : ℝ}
    (hp : 2<p) (hA : 0≤A) (hB : 0≤B) (hAB : A+B=1) (hx : 0<x) (hy : 0<y) :
    (A*x+B*y)^(1-p)≤A*x^(1-p)+B*y^(1-p) := by
  have hn : 0≤p-1 := by linarith only [hp]
  have hZ : 0≤A*x+B*y := add_nonneg (mul_nonneg hA hx.le) (mul_nonneg hB hy.le)
  have h1 := Real.rpow_le_rpow (one_div_nonneg.mpr hZ) (inv_weighted_mean hA hB hAB hx hy) hn
  have h2 := (convexOn_rpow (show 1≤p-1 by linarith only [hp])).2
    (show 1/x∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hx.le)
    (show 1/y∈ Set.Ici (0:ℝ) from one_div_nonneg.mpr hy.le) hA hB hAB
  simp only [smul_eq_mul] at h2
  have pow (z : ℝ) (hz : 0≤z) : (1/z)^(p-1)=z^(1-p) := by
    rw [one_div,←Real.rpow_neg_one,←Real.rpow_mul hz]
    congr 1
    ring
  simpa only [pow _ hZ,pow _ hx.le,pow _ hy.le] using h1.trans h2

/-- Three rational anchors in this family yield the affine receiver rows used in the replay. -/
private theorem mixed_receiver_affine {p c t x y j : ℝ} (hp : 2<p) (hc : 0≤c)
    (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+c*y^(1-p)≤j^(1-p)) :
    j≤(x+c*t^p*y)/(1+c*t^(p-1))^(1+1/(p-1):ℝ) := by
  let D := 1+c*t^(p-1)
  let A := 1/D
  let B := (c*t^(p-1))/D
  let M := A*x+B*(t*y)
  have hD : 0<D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc (Real.rpow_nonneg ht.le _))
  have hA : 0<A := one_div_pos.mpr hD
  have hB : 0≤B := div_nonneg (mul_nonneg hc (Real.rpow_nonneg ht.le _)) hD.le
  have hAB : A+B=1 := by dsimp [A,B]; rw [←add_div]; exact div_self hD.ne'
  have hM : 0<M := add_pos_of_pos_of_nonneg (mul_pos hA hx) (mul_nonneg hB (mul_nonneg ht.le hy.le))
  have hMean := inverse_power_weighted_mean hp hA.le hB hAB hx (mul_pos ht hy)
  have cut : A*x^(1-p)+B*(t*y)^(1-p)=(x^(1-p)+c*y^(1-p))/D := by
    dsimp [A,B]
    rw [Real.mul_rpow ht.le hy.le,show 1-p= -(p-1) by ring,Real.rpow_neg ht.le]
    field_simp [hD.ne',(Real.rpow_pos_of_pos ht (p-1)).ne']
  rw [cut] at hMean
  have hPow : D*M^(1-p)≤j^(1-p) := by
    rw [mul_comm D]
    exact ((le_div_iff₀ hD).mp hMean).trans hRec
  have hDivPower : (M/D^(1/(p-1):ℝ))^(1-p)=D*M^(1-p) := by
    rw [Real.div_rpow hM.le (Real.rpow_nonneg hD.le _),←Real.rpow_mul hD.le]
    have exp : (1/(p-1:ℝ))*(1-p)= -1 := by
      field_simp [show p-1≠0 by linarith only [hp]]
      ring
    rw [exp,Real.rpow_neg_one]
    field_simp [hD.ne']
  have result := (Real.rpow_le_rpow_iff_of_neg
    (div_pos hM (Real.rpow_pos_of_pos hD _)) hj (show 1-p<0 by linarith only [hp])).mp
      (hDivPower.trans_le hPow)
  have mean : M=(x+c*t^p*y)/D := by
    have hT : t^(p-1)*t=t^p := by
      rw [←Real.rpow_add_one ht.ne']
      congr 1
      ring
    dsimp [M,A,B]
    field_simp [hD.ne']
    linear_combination c*y*hT
  have denominator : M/D^(1/(p-1):ℝ)=(x+c*t^p*y)/D^(1+1/(p-1):ℝ) := by
    rw [mean,Real.rpow_add hD,Real.rpow_one,div_div]
  rwa [denominator] at result


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 3000000

private noncomputable def flipMinorityEntry (P : PairSignMatrix) (d : Fin 3) : PairSignMatrix :=
  fun i j => if i=0 ∧ j=d then -P i j else P i j

private theorem flipMinorityEntry_sameAbs (P : PairSignMatrix) (d : Fin 3) :
    pairOrbitSameAbs (flipMinorityEntry P d) P := by
  intro i j
  by_cases h : i=0 ∧ j=d <;> simp [flipMinorityEntry,h]

private theorem powerSum_oneColumn {p : ℝ} {u v : Fin 3 → ℝ} (d : Fin 3)
    (hRest : ∀ j, j≠d → u j=v j) :
    powerSum p u=powerSum p v+(|u d|^p-|v d|^p) := by
  let indices : Finset (Fin 3) := Finset.univ.erase d
  have sumSame : (∑ j ∈ indices,|u j|^p)=(∑ j ∈ indices,|v j|^p) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRest j (Finset.mem_erase.mp hj).1]
  have first := Finset.sum_erase_add Finset.univ (fun j => |u j|^p) (Finset.mem_univ d)
  have second := Finset.sum_erase_add Finset.univ (fun j => |v j|^p) (Finset.mem_univ d)
  change (∑ j ∈ indices, |u j|^p)+|u d|^p=powerSum p u at first
  change (∑ j ∈ indices, |v j|^p)+|v d|^p=powerSum p v at second
  linarith only [first,second,sumSame]

private theorem norm_eq_of_powerSum_change {p : ℝ} (hp : 0<p) {u v : Fin 3 → ℝ} {d : ℝ}
    (h : powerSum p u=powerSum p v+d) : lpNorm p u=(lpNorm p v^p+d)^(1/p:ℝ) := by
  have he := congrArg (fun z : ℝ => z^(1/p:ℝ)) h
  simp only [powerSum_eq_lpNorm_rpow hp] at he
  rw [←Real.rpow_mul (lpNorm_nonneg p u),show p*(1/p)=1 by field_simp [hp.ne'],Real.rpow_one] at he
  exact he

/-- At an orbit minimum, an actual mixed column gives the receiver inequality for its smaller partner. -/
private theorem mixed_column_receiver_at_zero {p C a b c : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (d : Fin 3) (h₀ : P 0 d= -a) (h₁ : P 1 d=b) (h₂ : P 2 d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P 2)^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P 0)^(1-p)≤
      lpNorm p (pairOrbitRow P 1)^(1-p) := by
  let Q := flipMinorityEntry P d
  let δ := signedColumnGap p (a/2) ((b+c)/2)
  let ε := signedColumnGap p (a/2) ((c-b)/2)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have gaps : 0<δ ∧ 0≤ε ∧ ε≤δ := by
    have h := signedColumnGap_swap_bounds hp ha hb (hb.trans hbc) hActive
    have he : |b-c|=c-b := by rw [abs_of_nonpos (sub_nonpos.mpr hbc)]; ring
    simpa only [δ,ε,he] using h
  have restT (j : Fin 3) (hj : j≠d) : pairOrbitTotal Q j=pairOrbitTotal P j := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,hj,smul_eq_mul]
  have restR (i j : Fin 3) (hj : j≠d) : pairOrbitRow Q i j=pairOrbitRow P i j := by
    simp [pairOrbitRow,restT j hj,Q,flipMinorityEntry,hj]
  have totalQ : pairOrbitTotal Q d=(a+b+c)/2 := by
    simp [Q,flipMinorityEntry,pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have totalP : pairOrbitTotal P d=(-a+b+c)/2 := by
    simp [pairOrbitTotal,smul_eq_mul,h₀,h₁,h₂]
    ring
  have hT : powerSum p (pairOrbitTotal Q)=powerSum p (pairOrbitTotal P)+δ := by
    rw [powerSum_oneColumn d restT,totalQ,totalP]
    unfold δ signedColumnGap
    rw [show (a+b+c)/2=a/2+(b+c)/2 by ring,show (-a+b+c)/2=(b+c)/2-a/2 by ring]
  have change0 : powerSum p (pairOrbitRow Q 0)=powerSum p (pairOrbitRow P 0)+(-δ) := by
    rw [powerSum_oneColumn d (restR 0)]
    have q0 : Q 0 d=a := by simp [Q,flipMinorityEntry,h₀]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q0,h₀,δ,signedColumnGap]
    have eq₁ : (a+b+c)/2-a=(b+c)/2-a/2 := by ring
    have eq₂ : (-a+b+c)/2-(-a)=a/2+(b+c)/2 := by ring
    rw [eq₁,eq₂]
    ring
  have change1 : powerSum p (pairOrbitRow Q 1)=powerSum p (pairOrbitRow P 1)+ε := by
    rw [powerSum_oneColumn d (restR 1)]
    have q1 : Q 1 d=b := by simp [Q,flipMinorityEntry,h₁]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q1,h₁,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-b=a/2+(c-b)/2 := by ring
    have eq₂ : (-a+b+c)/2-b=(c-b)/2-a/2 := by ring
    rw [eq₁,eq₂]
  have change2 : powerSum p (pairOrbitRow Q 2)=powerSum p (pairOrbitRow P 2)+(-ε) := by
    rw [powerSum_oneColumn d (restR 2)]
    have q2 : Q 2 d=c := by simp [Q,flipMinorityEntry,h₂]
    simp only [pairOrbitRow,Pi.sub_apply,totalQ,totalP,q2,h₂,ε,signedColumnGap]
    have eq₁ : (a+b+c)/2-c= -((c-b)/2-a/2) := by ring
    have eq₂ : (-a+b+c)/2-c= -(a/2+(c-b)/2) := by ring
    rw [eq₁,eq₂,abs_neg,abs_neg]
    ring
  have firstNonneg : 0≤lpNorm p (pairOrbitRow P 0)^p-δ := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change0]
    exact powerSum_nonneg _ _
  have lastNonneg : 0≤lpNorm p (pairOrbitRow P 2)^p-ε := by
    rw [←powerSum_eq_lpNorm_rpow hp₀,sub_eq_add_neg,←change2]
    exact powerSum_nonneg _ _
  have hCost := minimal Q (flipMinorityEntry_sameAbs P d)
  unfold pairOrbitCost at hCost
  rw [norm_eq_of_powerSum_change hp₀ hT,norm_eq_of_powerSum_change hp₀ change0,
    norm_eq_of_powerSum_change hp₀ change1,norm_eq_of_powerSum_change hp₀ change2,
    ←sub_eq_add_neg,←sub_eq_add_neg] at hCost
  exact mixed_receiver_inverse_power hp₁ hC hTotal (hRows 0) (hRows 1) (hRows 2)
    (pair_orbit_minimum_total_largest hC minimal 0) gaps.1 gaps.2.1 gaps.2.2
    firstNonneg lastNonneg hCost


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2800000

private theorem three_sum_perm {α : Type*} [AddCommMonoid α] (e : Equiv.Perm (Fin 3))
    (u : Fin 3 → α) : u (e 0)+u (e 1)+u (e 2)=u 0+u 1+u 2 := by
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp e u

private theorem pairOrbitTotal_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitTotal (P ∘ e)=pairOrbitTotal P := by
  unfold pairOrbitTotal
  exact congrArg (fun x : Fin 3 → ℝ => (1/2:ℝ) • x) (three_sum_perm e P)

private theorem pairOrbitRow_perm (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    pairOrbitRow (P ∘ e) i=pairOrbitRow P (e i) := by
  simp only [pairOrbitRow,pairOrbitTotal_perm,Function.comp_apply]

private theorem pairOrbitCost_perm (p C : ℝ) (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) :
    pairOrbitCost p C (P ∘ e)=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_perm,pairOrbitTotal_perm]
  rw [three_sum_perm e (fun i => lpNorm p (pairOrbitRow P i))]

private theorem pairOrbitMin_perm {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (e : Equiv.Perm (Fin 3)) :
    ∀ Q, pairOrbitSameAbs Q (P ∘ e) → pairOrbitCost p C (P ∘ e)≤pairOrbitCost p C Q := by
  intro Q h
  have before : pairOrbitSameAbs (Q ∘ e.symm) P := by
    intro i j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i) j
  simpa only [pairOrbitCost_perm] using minimal (Q ∘ e.symm) before

private noncomputable def columnReflect (d : Fin 3) (σ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j=d then σ*v j else v j

private theorem columnReflect_abs (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (v : Fin 3 → ℝ) (i : Fin 3) : |columnReflect d σ v i|=|v i| := by
  by_cases h : i=d <;> simp [columnReflect,h,abs_mul,hσ]

private theorem columnReflect_norm (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p : ℝ) (v : Fin 3 → ℝ) : lpNorm p (columnReflect d σ v)=lpNorm p v := by
  unfold lpNorm
  simp only [Real.norm_eq_abs,columnReflect_abs d hσ]

private theorem pairOrbitTotal_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) :
    pairOrbitTotal (fun i => columnReflect d σ (P i))=columnReflect d σ (pairOrbitTotal P) := by
  ext j
  by_cases h : j=d <;> simp [pairOrbitTotal,columnReflect,h,smul_eq_mul] <;> ring

private theorem pairOrbitRow_reflect (P : PairSignMatrix) (d : Fin 3) (σ : ℝ) (i : Fin 3) :
    pairOrbitRow (fun j => columnReflect d σ (P j)) i=columnReflect d σ (pairOrbitRow P i) := by
  ext j
  rw [pairOrbitRow]
  change (pairOrbitTotal (fun i => columnReflect d σ (P i))) j-columnReflect d σ (P i) j=
    columnReflect d σ (pairOrbitRow P i) j
  rw [pairOrbitTotal_reflect]
  by_cases h : j=d <;> simp [pairOrbitRow,columnReflect,h] <;> ring

private theorem pairOrbitCost_reflect (P : PairSignMatrix) (d : Fin 3) {σ : ℝ} (hσ : |σ|=1)
    (p C : ℝ) : pairOrbitCost p C (fun i => columnReflect d σ (P i))=pairOrbitCost p C P := by
  simp only [pairOrbitCost,pairOrbitRow_reflect,pairOrbitTotal_reflect,columnReflect_norm d hσ]

private theorem pairOrbitMin_reflect {p C : ℝ} {P : PairSignMatrix}
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q)
    (d : Fin 3) {σ : ℝ} (hσ : |σ|=1) :
    ∀ Q, pairOrbitSameAbs Q (fun i => columnReflect d σ (P i)) →
      pairOrbitCost p C (fun i => columnReflect d σ (P i))≤pairOrbitCost p C Q := by
  intro Q h
  have h' : pairOrbitSameAbs Q P := by
    intro i j
    exact (h i j).trans (columnReflect_abs d hσ _ j)
  simpa only [pairOrbitCost_reflect P d hσ] using minimal Q h'

/-- The receiver comparison for row labels and orientation explicitly supplied by a signed chart. -/
private theorem mixed_column_receiver {p C a b c σ : ℝ} (hp : 2<p) (hC : 1<C)
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -a) (h₁ : σ*P (e 1) d=b) (h₂ : σ*P (e 2) d=c)
    (ha : 0<a) (hb : 0≤b) (hbc : b≤c) (hActive : 0<b+c)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p C P≤pairOrbitCost p C Q) :
    lpNorm p (pairOrbitRow P (e 2))^(1-p)+((C-1)/C)*lpNorm p (pairOrbitRow P (e 0))^(1-p)≤
      lpNorm p (pairOrbitRow P (e 1))^(1-p) := by
  let Q : PairSignMatrix := P ∘ e
  let R : PairSignMatrix := fun i => columnReflect d σ (Q i)
  have hMinR := pairOrbitMin_reflect (pairOrbitMin_perm minimal e) d hσ
  have hTotalR : lpNorm p (pairOrbitTotal R)=lpNorm p (pairOrbitTotal P) := by
    simp only [R,pairOrbitTotal_reflect,columnReflect_norm d hσ,Q,pairOrbitTotal_perm]
  have hRowsR (i : Fin 3) : lpNorm p (pairOrbitRow R i)=lpNorm p (pairOrbitRow P (e i)) := by
    simp only [R,pairOrbitRow_reflect,columnReflect_norm d hσ,Q,pairOrbitRow_perm]
  have H := mixed_column_receiver_at_zero hp hC R d
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₀)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₁)
    (by simpa only [R,Q,columnReflect,if_true,Function.comp_apply] using h₂)
    ha hb hbc hActive (by rwa [hTotalR]) (fun i => by rw [hRowsR]; exact hRows _) hMinR
  simpa only [hRowsR] using H


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem receiver_coefficient_mono {k K : ℝ} (hk : 1<k) (hK : k≤K) :
    (2*k-2)/(2*k-1)≤(2*K-2)/(2*K-1) := by
  have hk' : 0<2*k-1 := by linarith only [hk]
  have hKK : 0<2*K-1 := by linarith only [hk,hK]
  have eq (x : ℝ) (hx : 2*x-1≠0) : (2*x-2)/(2*x-1)=1-1/(2*x-1) := by
    field_simp [hx]
    ring
  rw [eq k hk'.ne',eq K hKK.ne']
  exact sub_le_sub_left (one_div_le_one_div_of_le hk' (by linarith only [hK])) 1

private def ReceiverSlopeBounds (p c t a b : ℝ) : Prop :=
  1/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ a ∧
  c*t^p/(1+c*t^(p-1))^(1+1/(p-1):ℝ) ≤ b

/-- Rational outward slope bounds transport the strict mixed receiver to one linear comparison. -/
private theorem mixed_receiver_affine_rounded {p c C t a b x y j : ℝ} (hp : 2<p)
    (hc : 0≤c) (hc' : c≤(C-1)/C) (ht : 0<t) (hx : 0<x) (hy : 0<y) (hj : 0<j)
    (hRec : x^(1-p)+((C-1)/C)*y^(1-p)≤j^(1-p)) (hSlopes : ReceiverSlopeBounds p c t a b) :
    j≤a*x+b*y := by
  have hRec' : x^(1-p)+c*y^(1-p)≤j^(1-p) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hy.le _))).trans hRec
  have h := mixed_receiver_affine hp hc ht hx hy hj hRec'
  let D := (1+c*t^(p-1))^(1+1/(p-1):ℝ)
  have split : (x+c*t^p*y)/D=(1/D)*x+(c*t^p/D)*y := by
    rw [add_div]
    ring
  change j≤(x+c*t^p*y)/D at h
  rw [split] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hSlopes.1 hx.le)
    (mul_le_mul_of_nonneg_right hSlopes.2 hy.le))


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The receiver rows are valid at the true orbit coefficient and a weaker certified anchor. -/
private theorem receiver310Rule.sound_of_mixed_orbit {p k k₀ c t σ u v w : ℝ} {a b : ℚ}
    (hp : 2<p) (hk₀ : 1<k₀) (hk : k₀≤k) (ht : 0<t)
    (hc : 0≤c) (hcAnchor : c≤(2*k₀-2)/(2*k₀-1))
    (P : PairSignMatrix) (e : Equiv.Perm (Fin 3)) (d : Fin 3) (hσ : |σ|=1)
    (h₀ : σ*P (e 0) d= -u) (h₁ : σ*P (e 1) d=v) (h₂ : σ*P (e 2) d=w)
    (hu : 0<u) (hv : 0≤v) (hvw : v≤w) (hActive : 0<v+w)
    (hTotal : 0<lpNorm p (pairOrbitTotal P)) (hRows : ∀ i,0<lpNorm p (pairOrbitRow P i))
    (minimal : ∀ Q, pairOrbitSameAbs Q P → pairOrbitCost p (2*k-1) P≤pairOrbitCost p (2*k-1) Q)
    (slope : ReceiverSlopeBounds p c t a b) :
    (receiver310Rule a b (e 1) (e 2) (e 0)).eval (chartPoint p (pairOrbitRow P))≤
      (receiver310Rule a b (e 1) (e 2) (e 0)).bound := by
  have hC : 1<2*k-1 := by linarith only [hk₀,hk]
  have hRec := mixed_column_receiver hp hC P e d hσ h₀ h₁ h₂ hu hv hvw hActive
    hTotal hRows minimal
  have hCoeff : (2*k₀-2)/(2*k₀-1)≤((2*k-1)-1)/(2*k-1) := by
    convert receiver_coefficient_mono hk₀ hk using 1 <;> ring
  exact receiver310Rule.sound_of_norm_compare _ _ _
    (mixed_receiver_affine_rounded hp hc (hcAnchor.trans hCoeff) ht (hRows (e 2)) (hRows (e 0))
      (hRows (e 1)) hRec slope)

/-- Ordering the two majority entries is one exact linear row in the chart replay. -/
private theorem pairOrbit_diff_eq_rows (P : PairSignMatrix) (i j d : Fin 3) :
    P i d-P j d=pairOrbitRow P j d-pairOrbitRow P i d := by
  simp only [pairOrbitRow,Pi.sub_apply]
  ring

private theorem receiver310Order_sound {p σ : ℝ} (P : PairSignMatrix) (i j d : Fin 3)
    (h : σ*P i d≤σ*P j d) (s : ℚ) (hs : (s:ℝ)=σ) :
    (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).eval
      (chartPoint p (pairOrbitRow P))≤
        (asRow ((fun k => s*coordForm j d k)-(fun k => s*coordForm i d k))).bound := by
  simp only [asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,Rat.cast_zero,hs]
  have eq := pairOrbit_diff_eq_rows P i j d
  have hdiff : σ*(P i d-P j d)≤0 := by linarith only [h, mul_sub σ (P i d) (P j d)]
  rw [eq,mul_sub] at hdiff
  exact hdiff


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem orbit_chart_cut_facts {p K : ℝ} {θ : ChartParameters}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (P : PairSignMatrix) (chart : ChartFacts θ p (pairOrbitRow P) o s)
    (hk : 1<(θ.k:ℝ)) (hd : 0<(θ.d:ℝ)) (hA : (θ.A:ℝ)≤3*(401523/500000))
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K) :
    (∀ i,0<signedPair (pairOrbitRow P) s i (o i 0)) ∧
    0<lpNorm p (pairOrbitTotal P) ∧ (∀ i,0<lpNorm p (pairOrbitRow P i)) ∧
    ∀ i,(smallRow310Rule i).eval (chartPoint p (pairOrbitRow P))≤(smallRow310Rule i).bound := by
  let X := pairOrbitRow P
  have hp := zero_lt_one.trans_le chart.pOne
  have hBelow : (θ.A:ℝ)<3 := hA.trans_lt (by norm_num)
  have hPairNorm (i : Fin 3) : 0<lpNorm p (pair X i) :=
    raw_pair_positive chart.pOne hk hBelow X chart.chart.raw i
  have hPair (i : Fin 3) : pair X i≠0 := by
    intro zero
    have H := hPairNorm i
    rw [zero,lpNorm_zero hp] at H
    exact (lt_irrefl 0) H
  have hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)) := by
    rw [chart.chart.raw.sum]
    exact chart.chart.raw.total_cap.trans (by linarith only [hA])
  have small := smallRow310Rule.sound_of_cut hPair chart.chart.raw.row_total hCap failure cut
  refine ⟨fun i => (mul_pos hd (hPairNorm i)).trans_le (chart.chart.main i),?_,?_,small⟩
  · rw [←pairOrbit_total_eq]
    exact zero_lt_one.trans_le chart.chart.raw.total_one
  · intro i
    have H := small i
    simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
      Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero] at H
    exact (mul_pos (by norm_num : (0:ℝ)<19/500) (hPairNorm i)).trans_le (sub_nonpos.mp H)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

















private theorem receiver310Coefficient8 (K : ℝ) (hk : (291254637/257300000 : ℝ)≤K) :
    (0:ℝ)≤(4001/20000 : ℝ) ∧ (4001/20000 : ℝ)≤(2*K-2)/(2*K-1) := by
  exact ⟨by norm_num,(show (4001/20000 : ℝ)≤(2*(291254637/257300000 : ℝ)-2)/(2*(291254637/257300000 : ℝ)-1) by norm_num).trans
    (receiver_coefficient_mono (by norm_num) hk)⟩


private theorem receiver310Cell8Anchor0 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (3/4 : ℝ) (2148431/2500000 : ℝ) (35109/500000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (3/4 : ℝ)
  have h4 : (⟨(3/4:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3/4:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(217052691741/400000000000:ℚ), (5445865598127/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) (right:=powerIntervalFromScaled (3/4:ℚ) (5426317293525,5445865598127)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(1085534774569/10000000000000:ℚ), (544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(11085534774569/10000000000000:ℚ), (5544722706453/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(5818199454713/5000000000000:ℚ), (11645789004351/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (11085534774569/10000000000000:ℚ) (11636398909426,11639738617645)) (right:=powerIntervalFromScaled (5544722706453/5000000000000:ℚ) (11642436125751,11645789004351)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(8586794760117/10000000000000:ℚ), (8593723950027/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(127179311567/312500000000:ℚ), (1021099799649/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) (right:=powerIntervalFromScaled (3/4:ℚ) (4069737970144,4084399198596)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(814151080927/10000000000000:ℚ), (5106775373/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(174773705891/2500000000000:ℚ), (351089742643/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(8593723950027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(351089742643/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


private theorem receiver310Cell8Anchor1 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (1 : ℝ) (1911923/2500000 : ℝ) (1529921/10000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := p - v0
  have h4 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v4 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v6 : ℝ := 1/v4
  have h6 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := v0 + v6
  have h8 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 ^ v4
  have h10 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 h4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v2 * v10
  have h12 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 + v12
  have h14 : (⟨(12000499999999/10000000000000:ℚ), (12000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v14 ^ v8
  have h16 : (⟨(13075840654571/10000000000000:ℚ), (654124111807/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12000499999999/10000000000000:ℚ) (13075840654571,13082482236136)) (right:=powerIntervalFromScaled (12000500000001/10000000000000:ℚ) (13075840654574,13082482236140)) h14 h8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v0 / v16
  have h18 : (⟨(7643809347109/10000000000000:ℚ), (477980740597/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 ^ p
  have h20 : (⟨(9999999999999/10000000000000:ℚ), (5000000000001/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) (right:=powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v2 * v20
  have h22 : (⟨(2000499999999/10000000000000:ℚ), (2000500000001/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v22 / v16
  have h24 : (⟨(95571503743/625000000000:ℚ), (191240094313/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h22 h16 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h18Hi : v18≤(477980740597/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h18.2
  have h24Hi : v24≤(191240094313/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h18Hi h24Hi
  exact ⟨by linarith only [h18Hi],by linarith only [h24Hi]⟩


private theorem receiver310Cell8Anchor2 (p : ℝ) (hp : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p) :
    ReceiverSlopeBounds p (4001/20000 : ℝ) (4/3 : ℝ) (6312193/10000000 : ℝ) (310279/1000000 : ℝ) := by
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (4001/20000 : ℝ)
  have h2 : (⟨(4001/20000:ℚ), (4001/20000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4001/20000:ℚ)
  let v4 : ℝ := (4/3 : ℝ)
  have h4 : (⟨(4/3:ℚ), (4/3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4/3:ℚ)
  let v6 : ℝ := p - v0
  have h6 : (⟨(169/80:ℚ), (17/8:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h0) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := 1/v6
  have h8 : (⟨(8/17:ℚ), (80/169:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := v0 + v8
  have h10 : (⟨(25/17:ℚ), (249/169:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v4 ^ v6
  have h12 : (⟨(1836255379391/1000000000000:ℚ), (9214352441139/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) (right:=powerIntervalFromScaled (4/3:ℚ) (18362553793910,18428704882278)) h4 h6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 * v12
  have h14 : (⟨(3673428886471/10000000000000:ℚ), (36866624117/100000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h12) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v0 + v14
  have h16 : (⟨(13673428886471/10000000000000:ℚ), (136866624117/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v16 ^ v10
  have h18 : (⟨(15842355670149/10000000000000:ℚ), (62026481017/39062500000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13673428886471/10000000000000:ℚ) (15842355670149,15856163529203)) (right:=powerIntervalFromScaled (136866624117/100000000000:ℚ) (15864908852489,15878779140352)) h16 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v0 / v18
  have h20 : (⟨(629771338943/1000000000000:ℚ), (6312192585629/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h0 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6120851264637/2500000000000:ℚ), (3071450813713/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) (right:=powerIntervalFromScaled (4/3:ℚ) (24483405058548,24571606509704)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v2 * v22
  have h24 : (⟨(2448952590981/5000000000000:ℚ), (4915549882267/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v24 / v18
  have h26 : (⟨(154228015223/500000000000:ℚ), (1551394876057/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h24 h18 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h20Hi : v20≤(6312192585629/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h20.2
  have h26Hi : v26≤(1551394876057/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h20Hi h26Hi
  exact ⟨by linarith only [h20Hi],by linarith only [h26Hi]⟩


























end HlawkaSchatten.DiagonalConstruction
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

private def supportWords : Array ℕ := #[411580092101684652485844089350347941955972373901546838308034225781052166847548134856327707925682806882187885151008138088842343070203861462583628540316470398735829709799180411138690412605640650313314985743303934306296389224334628791701138490959676171043042476792217577415891739518939755082978339886390150277724072372318877926346694250098418919873375227586379894983681366579746139490887620357096351139385372177676728,
  330750797023777882652518462867295165239423450997297625222674438115546008364058610742631168141531434178823050858599390672975259806311213098984711044920648232151667158681159670083333154679235731866954302596508215060079709664168842736063630561859750801687689332703799191993103775700222806014294923487283833259374346227426387718915908460684957773111519544137376991282296563590255787253167959314680150474488599978089326,
  833966425991185326321126134737446174248355724489249766351809236387304633100107229914403713641393580747148598773392074471046437900658088162340624303382340111361486394057114375900312161947482841178451252780827733820268431607574141319417312191095518145211380343321506340075227957671879840568314707179791261839061299360253152229923827502113314445587555959145097521112801633947525344034121856554523177794675681494389914,
  851434274746988373549593520192925376631357278403962012407246583672320207601943115123349376478555353878749519890272970810483935872273294443343425644405622404659992146840392571569616920242910694652451297854501729045335447905490974447653222941761952543157280302865051224154987013592320130986323936214349769258980685231475852506943795017192848390792429175354263665174032948188730610574203076271587834367845913069852884,
  255220356249708690625744938045261454420868115198433854665329262486484918202664918530296429065510737910365542252891379522025038231956755708937607628072501300706821395727985559396454552618382403697381742257349552586000069160728822094331419117912975369652834106596245231367080378240140045288261238613730320786116282420894426373104459945275917072764611635513226814339223540079872662278107607738617118569454003621553778,
  747422724632712082975983006728328852168892184644578198120996114488316443077339855890628327417459764938553963094927235699362111951216065719895929055625832678624067187488188904120173565898532286126554713930277587552469648208092818733437509180388280986390043652485173976570412865661756841150434408933242672250485425847917510293969675667549687512570863595000267900144177684215931392647545063233575198214888517104107941,
  140886049825965338316442473367432406645244947561159784246620167968642141369739964997759114485171447800318981788937665546512922745606019461122884829985368710704555501011144064921127831298086698454311611625317029655720568844905311289708709056909981654075248376734206516499482834453072835739400120206613170107611232783746416878997501892960029176214736924929705889830140956396647930091074534460508387286324629459735784,
  761880806978316531028573601769919689818550627214067541175951899800209928406799586136082688031380625588784876316456435881306266175261284920081585343467872327146174236769540422315083962340824429234660947306955007361156444929511427719606080547066815596592926603684099695971077003633059496401622380241844329519841618383537519424929876150611444443156204053567504917373821138291099457136403556360450610182370121901216684,
  241712589817866304197344777090132867652033547556762817528613493902005957364509532017386189235947021529725512102761207353942282624458007403153677927518321096829827816982420835684755054064627438551517893329697267126780683400110767577346717624807749325696124648003521660056908800481418884671762334422436360498977344486302472654513534730782617150615103019377985994493942264102839068938749157993545914635995405018027825,
  790560597928362523016016600186297697949341968326102305735297409477338639377036193826287295118489948286810719021671539292346615004930256194740023811189333144838146033801163929932837289096770153173001005558653066187384479755481283231703577594025758196291767194117150909981940323053262694919605312422377264578218760273230733774331203152288579563046072160880912662765908954692531911047517674398488350272542652946262901,
  614559314817025734348229302099809635742907166221520184339064670542183808899585020867767377631333664324204256182307578982046223618024134943155532643730328096866294787241616074615046249922956665883824465483883161644570347891231083556766727596733894638647965757823059504225411162648228100569773240070772390571006463958593157695811781741290530461779988880160191204966559444073084226619970547441007800987970279654582781,
  171578018869690082291977346804406671333825799672927984924524549117771426071070567799962674215707973607483448882316259392310939134711325023329305414068106753349611381620206334086508564608442805551143484437213702114897200183424947952992874878770280040276213974947346143551727157923860770131259732154695689939497671154579680774855182400822464690746367212015613861705824444721440936580296238445411745094891484008175478,
  613632276662743759077759138221695315673765532477639350167785070185238465485235602038963466383614059726907701217800844434364266483707550489282885632626316541528663493195221392472196665958334152160022322695618022343179792210720939357527686660572202719745100659820987466772731757205807672142072336912925284318364095490788803530859502773880977020325018793572909528407340635382474770321483956966997939104082523731706690,
  98751100617083153088652621724403990622416509840213929887650289792135688882657921043620311476192918474510519109343538649748143392645691691792838778054338298904398342951216742413808390704921559216894883539828782662051262176424352315220539535002038152219217962851065091104490888348995020089071034178590845751177556711398212698802567740468228917877792735108117695900253292456309455769157568744895151564122999952945746,
  741747206289754695184205994009237082560383415277487624547585722993174017857270602632157760906694484154206721162685825740487572735016421202663646342303984169529077680362401251442673369060208105109051496361848206500900458445365985970742982395778537973208447418661888160339422492853971159289786155967871617374201979640645750980068170582127824069126086100265580826814447705304506470928373146071775834389105679844667994,
  871635076440693266047689163361560233080749497679173207715407391787584231659736467145137603346267871077525719912909282281981288707289052715997978231278373770990519036544663679322233090490427655675111682943806819054161131467413810103842244002997138527008664994992947996503025884163593844176646076700638300112149127714275453023612574379643256780672082705600920508166561109309399398892227103210191491846329881684565711,
  254587002557648420637794700184400345788334224718438123054064089949042859176020481191504180492380310523756563027735762904247924986424050130945011379331072999064127316095051116420058568956624509925460175365027837702510291318653084528552965576206733922228658482031298403007852103597110791953439006905729790666242306072199977168729744095011732033674790178018064435199752420075009824216578613797870410025627801206838322,
  108883406012632420948269730792898735628024656658624638377426606287474239182659221218882287444709255410465895499454847711873253137968810541509958370425045155506994361305229966916989463277913691603508362365184961454929939191619204924426541923706286608809601045061245872678836086861898093790514226638397253933948009671061448143614879293796698778739953664278031428110720898877643565445553875096886818556856495161995513,
  169259714998123279012954665805833609309889077587163285582863557331455463811626802579500587471510221220525359677533980311779320423420410489233823728391485879854787286005416303198757962157122316069954557229241354147648966217260533248534510707270313838365271782443631611335830986118849041042166540720561768208220713934732958182037550459959479499322585295224693501762647399281641883228857118852756066515120126050782821,
  750706440768616012249741877343491287800097040138788042046982088135653556029995083107136541509420927500007326285798408854170880871132562347819678466375459838562703878770807353682546425860357093231685041617251398441677799009476842180501186904749599699174977421544547327033332197824989011807872695250459933072565130616336343317274039090106435396365712646585467499514638071957392771818961446888953640731687036866560385,
  849870110454702675783221746540340041782245791810334632022446150053457541749273183264027683766572699448054772922955883860282005233794204724611370272990977783944052351577665549631060591563532847042205280707881130817978744652875201772737045817929366304803441275404560152102090195715881062176901566987464936399908683680928818415376819676571058330960208605454835407890142396715968361670962316721147301705582687090628167,
  235500044249724660465713833480703639658611282547401356229863439634604282125576757239609491463538413703869292973566212832202740836782405231946012041077845885673317368236867841258924155316803978324724218345590513876357085989776024479237872256394012889021326540337323560520964616341324275576813481384670995011150098325185596428930334719769926513982246233004521350574603358043290511221056489960654017956518932185410555,
  170866112178224607161006396749253816643583183624880447762812223236802930722216185353629339431750891523278792652990146741037590500719159632455043168370040518712004621972154388661432136035720456874721158078128534697430963353779334552121529455417751921142806407225390742525152602801990723346061775640223613664901530644192443121323249892077269733093473745701011294434761057058734025263133752216790196667491160745488936,
  15623192116212129837047890265339335221891082704084865071645286537785081243901207549550928049888447492069]

private def model : ClippedChartReplay 128 372 39 7 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3775525021/125000000000:ℚ),(-27833278649/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(-5680635331/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 372 39 7 :=
  .split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3292149954714947483646556909635795017045389920567774516742566726896084655898848748274851505056447530289319939163578837406734442830655574885785940141364408243440805990349170754638839605755638627547097103170821853632674956070452352207085333522120834 (-4878138328511164663906953/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281268458427634624765464462441488410024310065453779495496260193852108871530249597641017113814766213863478525165726388457621041813571126794503765247263158062805780323889711497389988327152148243674183711049255714616069012754274588764141426047582338 (-972402940419923170805193/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252355114344863853992803325205164179866681839248357273769545092164760703711353683305134451986618838400990291229169847410323961048008952503084216788980269428054889667920117791665209696952863087266811524452031398560200055812965638618745149428723842 (-2409586175954167422648339/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274350862298286797221965592179221991208073393073137937890690194803824887047128446916675317088797475631913197154137480455429648497910739215738773865347988977993915485108318998155649538391760830091343462207245087784953353458763334545728493638328450 (-4851764533203263919667593/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3278202031337245650482174742217739556819615046074449564776122307311954034029059829100662222720288346513560413244343945878115937162969366248858767730451830430345438914031419071473068262849060694654105749168191918208355693305936950710663889401069696 (-4857470987151148144954743/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290075108255203645328537393214700402055195938889226578820963669254733182516380154783512030389397228656016030363224117363373772155958990525588049939026202062516536847004221999587353789551894066181794887104487791068053695456202418727590679417589890 (-609382987101490279096521/160812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287407746200463501972794605140954129862823183139466857338878990446215983418732438070702096591550823306670963680567833759889900705265276025142718764463934394590084247679261782978219358370335165974912944390823372175278352534613984392286259115556992 (-121777787365573932865857/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289569589411010956013284414555324419977735032127997900891373019890028142475792521719144973923038018487735580007008054582756259907881032993039478687687719899759748994719693050895668470969234637950159859118771935526867055086562103069065432300466306 (-2437157509102153029350571/643250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3291738803903138621597032400608410172504872465366561451833527590134330859397329929960744616427000888205698077029419610414289238072179897350744027931404417332094687771436776831104887059532026209886266691906480895949171924366378502797653433658089602 (-4877529072941618230918347/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3217639633969026038760531079562857505881363030180851655047719826792700215317165567998498225011905414293682275655269843731587158505775454544712435159492349752690224618404347537858406081793891059608128637146932885005720929620455601430567317493940353 (-297983298995782827790401/80406250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3273342585584627641495072227660454805094057053099982261734115076765610992132927419180514752449022634044215649184662045910134517727152720709128884858698425871838426469609305226454880579294693621607274050751815543690317755290397380803923550987001986 (-4850270580290460932242251/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3209620226595438791025163229410051698883834418730313494869174655328694565188240643247749732722187140754520270763405426827343166216393879879026574442829434718505907399656274473982271212916055528755859913132009027368755077334284162543283031614140546 (-951170056087338301538967/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3249422594528690829062697204348701292451795514479657454992297764990303610724892096026649271794794849696277262221602621273244057768046309346170712121864213816902062725160368188539124415887019615002180256609905831839886412870428165850225878618902658 (-4814827081153960826938329/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3283385032071446450767087666994626958706068982227494719481660661702488665649361405802402846537999421444554494308144981985375225557755715611367982689778419637572919076323203669406197798484531329411304774450016397429525344402125279814541359431176459 (-4865150908998740992833969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251478296493871156705290447783936926140293585356707520617024491106736464292110720724863667495668456472672696635858435980288736936251908717162584012700596042677692178582655159753204004605610418808284969990165241057100256133200005577846432231329922 (-963574615146065468055729/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3265743888246664478050568049314916566770685457894952785546551460208525676758982535646200526202501361074282124249011038997180009034114732068601120865255841328965298403633188825493118816536802304684598266556173376571234460470500308727916564821610626 (-4839011243518984910727927/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251525259111146399118264061449796562067190869187348519131830958513557379199063400686295854745046948197235783398012196358065729699243549514104559879294433126424007496264446478975398819158154019694539447976030277127826501236730229312571047698354305 (-1204485656852679617073819/321625000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290227300475248024507171292232158438958817441275533572588774285024940895049099844596932471989227486414355787801329423236564071572656279930177012445423671017408645100516838883573700568884300077806141172294964562366831043253188958191656882113761546 (-975057880561564772233023/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262332730019481841162667801038136713197427169082798246042913382873823201778610453044798153748854721849628532237275311926193074799233479337571874132600493660057793009363670007588124696301177887874779330943396401134582535238244755941370540281012353 (-4833956659708524279863481/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2804518241566963638271519158294190504247479887883393125366796640872988529034034716462093162472924695831621523058595432945074292489594132765474604927638571391001032689452185451793917858885567971224427527331826209698090485507383348984559965947928706 (-4874255618178830256574953/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840726706002481349287735683571224747019556327396079903586273328379633230080855810979750000656464475413486088966902966843116220993686056443687119040852753701945471509815447392455894195865980866806517187138905516008335690334323177559588480990728458 (-4748028984860637399829551/1286500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291576427332925577313096820795273410112840670566751191891920244859731148544383802928589588454671858196795365611211195512828545659288763510041458618113962286420408105047874453931211078738241748860864622325194203200935844937491900876115357973209218 (-4877288470725724530050631/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3245755290778332432810172566970474307318067321268466426675313084043266431977498390419954871821209836967435367064987506595777298483092536689309281245914170491291009096854884878900380449305306732740712874513529199100886911466597479168609624104501378 (-4831208703981912615650631/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2180945952598240028117988743013697151855657790164776976262660133066166617656594983097045034339146739370041912449506181237709014808463645393048185391233066618197576614093560498044316051210864179955727246644539425168895033947863897103695399470137621 (-2429826100583463362198253/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3216208146714330235228022505868524331746267823074981856073473205226231450685872672934913624821081993306666257041401654974447419391841164964222428945791778073213710206891984162680787175213851551037837533000389064582358928501241209343491221060821271 (-2396246178506082611154183/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2521950815388853916548405050127718832475348662962075758967602840346264212929190004752023934528819193263568427664614033360972918755722327143436943712100114699744803131788171195833628394622668289749598486103411320494271704405951276142120098502431001 (-2426803865858064732080727/643250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3115562647586461052266763645419405308638044271818348291563604084431413151589539332494272923347037499376650339545491924562985891292418157445718991598262901093315728391857607490838025852453299550957260528307806566975761859833182040317331033613987970 (-4844242709725090039875699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2276333305594880635362609973511100944561125288445751130437101908242856458582309594319627654492483318458883995783852155810482579584127442815954908059203581202752658394161555943273762751256180812195642531012303687857876106807486349634512398997250178 (-78672454128385383688521/20750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2930776365539464799896691693761531208461179588831144872679311841934680502680905673067503617581541050999697476154505502166637291687222609910138763448320531169298177966259499534001331801840055846310731150242314605210377454481319715810474436435075202 (-29357643537555505269129/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2446915857351107567540504860999776009398807973082142043387407079968501793540289364749797567014812044107061836642509334263421902305858894162957726327153445577743351277167697595010955395684099457504526377637178107993986194270709373140218273874681986 (-1208599353166809846774237/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1519178703925490402574553251726025307010222051131339799064881520441317535563672656398476357436261934558702528321348368146210604644306792836372779719295248191321914325502837698095999545723609217164260271350723495967498241762565125644269863928606850 (-2416171498711888049781729/643250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2816636472203055778137515843888153927838800186250684115042588468649488607227114221567666969517878370279185649447768264776399781333620929514086315922744837917144821289830199181541790917825649051136783077289227242247780719321457605752823722119512194 (-4846562360906663804113221/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2755456423951059387070381021976546569433472624080457354624778309111020416550762406525374430546095286140128370866506772661596462831556302867953380493309002558633205844777791434267593835854296641228967292548322079182715259164764282634291145512689794 (-2438194945095835638252603/643250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2356406782038471866980909370412860576018657848337534115156653092160048712695477773547953646208230441416409339206090399928863729033090782644774311984080030865937382999437326115846537044855388107115805421938206347603265211002334058070686899503841410 (-2432505923507319509144433/643250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3261638657439040447147746832053435904250073227184475878507633384879436506606471989040717312948148001148893293790541975509841539829280817849082557510008497132343324796136490433316627133168553644756927539102949754626886389677109173775703249764421919 (-4832928128073377177025669/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229885833178980257771892122498021362903461998920673640111666565781442415271802508754971641908823045017794468853864430378496677663480064583785643172042083932776338307351424224503157675751386769489586300100758746349098049557685613143473888638984321 (-2392939234398321285427809/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2113697750743009024864491879100024615558465852976466950651045847748752647756978781759750073886325935748919797065856174661538304943434641995132256348293668215020195573452755358651746763000644342385325863216527675292752873282425609743625968007385364 (-2436167195026896348459507/643250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2979464149220774532491803969653426969837894427851287596851462702429082546947608764986356947452326219792025382162433561166181424383742299441072543692859359633675739120882434927480115943509063629444876451596898333876156698741016390061773523697361183 (-4876893023236061352158391/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2451261240866041086153056122716573029914921295826286960623621284057419076906135227255887091902266948939216500187539654328524615815982770184694946566243134948429369025500130626349787838968771624757942258332562883905118659137718264948980035389198465 (-604873414057374763994403/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1575033639385685365000308833091446149680664649686281213336156760530427665066604363482364227300835503121890916093943137813625725596207921291907456665779214119624398323664285061600216465003686357771324734716186708413095539921901668720589981292478742 (-4854850308310907980272459/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1615898279321344198175970141898764240667549950414616754317313010855102890593937770365468828627674214860395927225781738372920363172247587854259520414249834711141833852229385449845207938505819905585037613932090368792390180170227726474335930937295126 (-1207096693595656421241711/321625000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2668799976305539149026060623446103113330761170120018370912088315585854043145055817953266293466289158269803998870702676198315045710856410349773280406225344068018209356726899991898402485081237625258377206536879035778062146683127180326027632884891918 (-2430297384605990436852417/643250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2522509313691469821771603967622083030548858853182566502787718424293726049727790128947183597188111572778526507661612456889042504429512194350343746076560659032249579748488753856482787481824228373359307090933881279169848857722123366019030925195956354 (-4876542419465659787407611/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421514837776993306416771759116370453169541364740357254134996649444825381878424002737991622660714803746040719126280322274271528082437237143272659386081065484443118676255142624605717491980110511434177262238775268759988463278559154442465151750766877 (-1211038551090200830104453/321625000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2986559515656780701450844636430517480139661826187133215413118973193916365120167862650790967443794945496280256673019731366703225685616009382887211378613651361229382576466428829717424269255176897233180035916770213434101932648597374767254814012149890 (-4861608094972821845941893/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931427940877277787032286269571251257336867797018963017560851095509807625682898532620077948468838484496128861417955406005458912758741935751574355569819893850801508673104345082074205238067858684545463054537205522202008175111685721702294340849520911 (-971773204153252597647711/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2079289728345162806008538274013916963339446269115231631345808628573036981419204137740062478640501701345995503602899764023503770182095108817679636383727553918856453677236159039713289540242233949514338658498258928262544245738951243903883305184764033 (-4745380041644287075820127/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2854710756474005348926585420535431995398525160400307266775857512135737287470286498608909825332631367869240313783712922830836400657595778770152157349912826136277972899464213691093947206230195030835311848154686326372266767382751109108486706720297231 (-4810241354780006503550151/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2851302906207107617750941737397192425238983839506374025111607520731420374402756856729827856187717096381874000174354587399856466705064788762995233066712064839054986812704781304876085189149435845772935701662665262908035704711726926766702844722303105 (-4787414525812610710061097/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1296661358022317880632582754424350813938509492597204139281550286445970327321210179219535966237909248196684046238783136831099904833958834563950665269228448167645063763345478427989678892283903850782794112728023654113217737719438438874540997062091043 (-969002085502258517078223/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1209573234583063096226630428357353206396733002926093143591139346398605741303469901880974328982330938651660065783588883676338659430337113156916503716128179482337762764258355085536423658433813334219091499966747236968004101639430684815328722988978469 (-4810755497382655614350409/1286500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2442063626598481747935026086655033827342295530261314221710517839947346385653865681676593247421978752142040101289096936323676132996088635794923091231546379748467056494592834846575014674621038106042092702209735629537231781051354489889729131414667394 (-119980973896972598323587/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1848035877000623425222644037352751024112079895461515081135985941961051297473337617383101246492282296985927618996235126854091641236374003413299284267731825292763099083733856558452546355008783676350077432584703653463855518504187868106118815958712450 (-4877381915493875628964191/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1276324591222250327113952833168409747144508784639114242025267120154548971271298073993657561056481934203063247856117510248050554591837010468972618555046286662912616745058159091440539901517695294327396343218618632225588914296938694754264336860819585 (-2420926235402320982310699/643250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1767983081820546624918382984345120584166803443349220762260753044014438744491794960918824107845710101039508396679569818885399256446067491180884851455441752471213588616329122306854558262727864179048033157024628116486958623647835768584952755819270415 (-4821759144394695279372507/1286500000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤372) (j : Fin n) :
    Fin 372 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough372 : ∀ j : Fin 52,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h372 : j.val<372
  · let offset : Fin 52 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough372 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 372 39 7 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3292149954714947483646556909635795017045389920567774516742566726896084655898848748274851505056447530289319939163578837406734442830655574885785940141364408243440805990349170754638839605755638627547097103170821853632674956070452352207085333522120834 (-4878138328511164663906953/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281268458427634624765464462441488410024310065453779495496260193852108871530249597641017113814766213863478525165726388457621041813571126794503765247263158062805780323889711497389988327152148243674183711049255714616069012754274588764141426047582338 (-972402940419923170805193/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252355114344863853992803325205164179866681839248357273769545092164760703711353683305134451986618838400990291229169847410323961048008952503084216788980269428054889667920117791665209696952863087266811524452031398560200055812965638618745149428723842 (-2409586175954167422648339/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274350862298286797221965592179221991208073393073137937890690194803824887047128446916675317088797475631913197154137480455429648497910739215738773865347988977993915485108318998155649538391760830091343462207245087784953353458763334545728493638328450 (-4851764533203263919667593/1286500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3278202031337245650482174742217739556819615046074449564776122307311954034029059829100662222720288346513560413244343945878115937162969366248858767730451830430345438914031419071473068262849060694654105749168191918208355693305936950710663889401069696 (-4857470987151148144954743/1286500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 372 39 7 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3290075108255203645328537393214700402055195938889226578820963669254733182516380154783512030389397228656016030363224117363373772155958990525588049939026202062516536847004221999587353789551894066181794887104487791068053695456202418727590679417589890 (-609382987101490279096521/160812500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 372 39 7 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 372 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3287407746200463501972794605140954129862823183139466857338878990446215983418732438070702096591550823306670963680567833759889900705265276025142718764463934394590084247679261782978219358370335165974912944390823372175278352534613984392286259115556992 (-121777787365573932865857/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289569589411010956013284414555324419977735032127997900891373019890028142475792521719144973923038018487735580007008054582756259907881032993039478687687719899759748994719693050895668470969234637950159859118771935526867055086562103069065432300466306 (-2437157509102153029350571/643250000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 372 39 7 :=
  .split 0 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3291738803903138621597032400608410172504872465366561451833527590134330859397329929960744616427000888205698077029419610414289238072179897350744027931404417332094687771436776831104887059532026209886266691906480895949171924366378502797653433658089602 (-4877529072941618230918347/1286500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 372 39 7 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3217639633969026038760531079562857505881363030180851655047719826792700215317165567998498225011905414293682275655269843731587158505775454544712435159492349752690224618404347537858406081793891059608128637146932885005720929620455601430567317493940353 (-297983298995782827790401/80406250000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 372 39 7 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3273342585584627641495072227660454805094057053099982261734115076765610992132927419180514752449022634044215649184662045910134517727152720709128884858698425871838426469609305226454880579294693621607274050751815543690317755290397380803923550987001986 (-4850270580290460932242251/1286500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 372 39 7 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3209620226595438791025163229410051698883834418730313494869174655328694565188240643247749732722187140754520270763405426827343166216393879879026574442829434718505907399656274473982271212916055528755859913132009027368755077334284162543283031614140546 (-951170056087338301538967/257300000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 372 39 7 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3249422594528690829062697204348701292451795514479657454992297764990303610724892096026649271794794849696277262221602621273244057768046309346170712121864213816902062725160368188539124415887019615002180256609905831839886412870428165850225878618902658 (-4814827081153960826938329/1286500000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 372 39 7 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 372 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3283385032071446450767087666994626958706068982227494719481660661702488665649361405802402846537999421444554494308144981985375225557755715611367982689778419637572919076323203669406197798484531329411304774450016397429525344402125279814541359431176459 (-4865150908998740992833969/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251478296493871156705290447783936926140293585356707520617024491106736464292110720724863667495668456472672696635858435980288736936251908717162584012700596042677692178582655159753204004605610418808284969990165241057100256133200005577846432231329922 (-963574615146065468055729/257300000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 372 39 7 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3265743888246664478050568049314916566770685457894952785546551460208525676758982535646200526202501361074282124249011038997180009034114732068601120865255841328965298403633188825493118816536802304684598266556173376571234460470500308727916564821610626 (-4839011243518984910727927/1286500000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 372 39 7 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3251525259111146399118264061449796562067190869187348519131830958513557379199063400686295854745046948197235783398012196358065729699243549514104559879294433126424007496264446478975398819158154019694539447976030277127826501236730229312571047698354305 (-1204485656852679617073819/321625000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 372 39 7 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 372 39 7 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290227300475248024507171292232158438958817441275533572588774285024940895049099844596932471989227486414355787801329423236564071572656279930177012445423671017408645100516838883573700568884300077806141172294964562366831043253188958191656882113761546 (-975057880561564772233023/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3262332730019481841162667801038136713197427169082798246042913382873823201778610453044798153748854721849628532237275311926193074799233479337571874132600493660057793009363670007588124696301177887874779330943396401134582535238244755941370540281012353 (-4833956659708524279863481/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2804518241566963638271519158294190504247479887883393125366796640872988529034034716462093162472924695831621523058595432945074292489594132765474604927638571391001032689452185451793917858885567971224427527331826209698090485507383348984559965947928706 (-4874255618178830256574953/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840726706002481349287735683571224747019556327396079903586273328379633230080855810979750000656464475413486088966902966843116220993686056443687119040852753701945471509815447392455894195865980866806517187138905516008335690334323177559588480990728458 (-4748028984860637399829551/1286500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 3291576427332925577313096820795273410112840670566751191891920244859731148544383802928589588454671858196795365611211195512828545659288763510041458618113962286420408105047874453931211078738241748860864622325194203200935844937491900876115357973209218 (-4877288470725724530050631/1286500000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 372 39 7 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3245755290778332432810172566970474307318067321268466426675313084043266431977498390419954871821209836967435367064987506595777298483092536689309281245914170491291009096854884878900380449305306732740712874513529199100886911466597479168609624104501378 (-4831208703981912615650631/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2180945952598240028117988743013697151855657790164776976262660133066166617656594983097045034339146739370041912449506181237709014808463645393048185391233066618197576614093560498044316051210864179955727246644539425168895033947863897103695399470137621 (-2429826100583463362198253/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3216208146714330235228022505868524331746267823074981856073473205226231450685872672934913624821081993306666257041401654974447419391841164964222428945791778073213710206891984162680787175213851551037837533000389064582358928501241209343491221060821271 (-2396246178506082611154183/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2521950815388853916548405050127718832475348662962075758967602840346264212929190004752023934528819193263568427664614033360972918755722327143436943712100114699744803131788171195833628394622668289749598486103411320494271704405951276142120098502431001 (-2426803865858064732080727/643250000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 372 39 7 :=
  .split 1 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 372 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3115562647586461052266763645419405308638044271818348291563604084431413151589539332494272923347037499376650339545491924562985891292418157445718991598262901093315728391857607490838025852453299550957260528307806566975761859833182040317331033613987970 (-4844242709725090039875699/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2276333305594880635362609973511100944561125288445751130437101908242856458582309594319627654492483318458883995783852155810482579584127442815954908059203581202752658394161555943273762751256180812195642531012303687857876106807486349634512398997250178 (-78672454128385383688521/20750000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 372 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2930776365539464799896691693761531208461179588831144872679311841934680502680905673067503617581541050999697476154505502166637291687222609910138763448320531169298177966259499534001331801840055846310731150242314605210377454481319715810474436435075202 (-29357643537555505269129/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2446915857351107567540504860999776009398807973082142043387407079968501793540289364749797567014812044107061836642509334263421902305858894162957726327153445577743351277167697595010955395684099457504526377637178107993986194270709373140218273874681986 (-1208599353166809846774237/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1519178703925490402574553251726025307010222051131339799064881520441317535563672656398476357436261934558702528321348368146210604644306792836372779719295248191321914325502837698095999545723609217164260271350723495967498241762565125644269863928606850 (-2416171498711888049781729/643250000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 372 39 7 :=
  .split 1 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 372 39 7 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2816636472203055778137515843888153927838800186250684115042588468649488607227114221567666969517878370279185649447768264776399781333620929514086315922744837917144821289830199181541790917825649051136783077289227242247780719321457605752823722119512194 (-4846562360906663804113221/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2755456423951059387070381021976546569433472624080457354624778309111020416550762406525374430546095286140128370866506772661596462831556302867953380493309002558633205844777791434267593835854296641228967292548322079182715259164764282634291145512689794 (-2438194945095835638252603/643250000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 372 39 7 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 372 39 7 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 2356406782038471866980909370412860576018657848337534115156653092160048712695477773547953646208230441416409339206090399928863729033090782644774311984080030865937382999437326115846537044855388107115805421938206347603265211002334058070686899503841410 (-2432505923507319509144433/643250000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 372 39 7 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 372 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3261638657439040447147746832053435904250073227184475878507633384879436506606471989040717312948148001148893293790541975509841539829280817849082557510008497132343324796136490433316627133168553644756927539102949754626886389677109173775703249764421919 (-4832928128073377177025669/1286500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3229885833178980257771892122498021362903461998920673640111666565781442415271802508754971641908823045017794468853864430378496677663480064583785643172042083932776338307351424224503157675751386769489586300100758746349098049557685613143473888638984321 (-2392939234398321285427809/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2113697750743009024864491879100024615558465852976466950651045847748752647756978781759750073886325935748919797065856174661538304943434641995132256348293668215020195573452755358651746763000644342385325863216527675292752873282425609743625968007385364 (-2436167195026896348459507/643250000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 372 39 7 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2979464149220774532491803969653426969837894427851287596851462702429082546947608764986356947452326219792025382162433561166181424383742299441072543692859359633675739120882434927480115943509063629444876451596898333876156698741016390061773523697361183 (-4876893023236061352158391/1286500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2451261240866041086153056122716573029914921295826286960623621284057419076906135227255887091902266948939216500187539654328524615815982770184694946566243134948429369025500130626349787838968771624757942258332562883905118659137718264948980035389198465 (-604873414057374763994403/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1575033639385685365000308833091446149680664649686281213336156760530427665066604363482364227300835503121890916093943137813625725596207921291907456665779214119624398323664285061600216465003686357771324734716186708413095539921901668720589981292478742 (-4854850308310907980272459/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1615898279321344198175970141898764240667549950414616754317313010855102890593937770365468828627674214860395927225781738372920363172247587854259520414249834711141833852229385449845207938505819905585037613932090368792390180170227726474335930937295126 (-1207096693595656421241711/321625000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 372 39 7 :=
  .split 2 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 372 39 7 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2668799976305539149026060623446103113330761170120018370912088315585854043145055817953266293466289158269803998870702676198315045710856410349773280406225344068018209356726899991898402485081237625258377206536879035778062146683127180326027632884891918 (-2430297384605990436852417/643250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2522509313691469821771603967622083030548858853182566502787718424293726049727790128947183597188111572778526507661612456889042504429512194350343746076560659032249579748488753856482787481824228373359307090933881279169848857722123366019030925195956354 (-4876542419465659787407611/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421514837776993306416771759116370453169541364740357254134996649444825381878424002737991622660714803746040719126280322274271528082437237143272659386081065484443118676255142624605717491980110511434177262238775268759988463278559154442465151750766877 (-1211038551090200830104453/321625000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 372 39 7 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 372 39 7 :=
  .split 1 true packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 372 39 7 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2986559515656780701450844636430517480139661826187133215413118973193916365120167862650790967443794945496280256673019731366703225685616009382887211378613651361229382576466428829717424269255176897233180035916770213434101932648597374767254814012149890 (-4861608094972821845941893/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931427940877277787032286269571251257336867797018963017560851095509807625682898532620077948468838484496128861417955406005458912758741935751574355569819893850801508673104345082074205238067858684545463054537205522202008175111685721702294340849520911 (-971773204153252597647711/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2079289728345162806008538274013916963339446269115231631345808628573036981419204137740062478640501701345995503602899764023503770182095108817679636383727553918856453677236159039713289540242233949514338658498258928262544245738951243903883305184764033 (-4745380041644287075820127/1286500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 372 39 7 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2854710756474005348926585420535431995398525160400307266775857512135737287470286498608909825332631367869240313783712922830836400657595778770152157349912826136277972899464213691093947206230195030835311848154686326372266767382751109108486706720297231 (-4810241354780006503550151/1286500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2851302906207107617750941737397192425238983839506374025111607520731420374402756856729827856187717096381874000174354587399856466705064788762995233066712064839054986812704781304876085189149435845772935701662665262908035704711726926766702844722303105 (-4787414525812610710061097/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1296661358022317880632582754424350813938509492597204139281550286445970327321210179219535966237909248196684046238783136831099904833958834563950665269228448167645063763345478427989678892283903850782794112728023654113217737719438438874540997062091043 (-969002085502258517078223/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1209573234583063096226630428357353206396733002926093143591139346398605741303469901880974328982330938651660065783588883676338659430337113156916503716128179482337762764258355085536423658433813334219091499966747236968004101639430684815328722988978469 (-4810755497382655614350409/1286500000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 372 39 7 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2442063626598481747935026086655033827342295530261314221710517839947346385653865681676593247421978752142040101289096936323676132996088635794923091231546379748467056494592834846575014674621038106042092702209735629537231781051354489889729131414667394 (-119980973896972598323587/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1848035877000623425222644037352751024112079895461515081135985941961051297473337617383101246492282296985927618996235126854091641236374003413299284267731825292763099083733856558452546355008783676350077432584703653463855518504187868106118815958712450 (-4877381915493875628964191/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1276324591222250327113952833168409747144508784639114242025267120154548971271298073993657561056481934203063247856117510248050554591837010468972618555046286662912616745058159091440539901517695294327396343218618632225588914296938694754264336860819585 (-2420926235402320982310699/643250000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 372 39 7 :=
  .split 2 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 372 39 7 :=
  .leaf (decodeClippedLeaf 16 1767983081820546624918382984345120584166803443349220762260753044014438744491794960918824107845710101039508396679569818885399256446067491180884851455441752471213588616329122306854558262727864179048033157024628116486958623647835768584952755819270415 (-4821759144394695279372507/1286500000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 372 39 7 :=
  .split 2 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 372 39 7 :=
  .split 1 true packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 372 39 7 :=
  .split 0 true packedTree40 packedTree47

private theorem packedTree48OK : packedTree48.check model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 372 39 7 :=
  .split 0 false packedTree23 packedTree48

private theorem packedTree49OK : packedTree49.check model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 372 39 7 :=
  .split 1 false packedTree22 packedTree49

private theorem packedTree50OK : packedTree50.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree49OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree50 from rfl]
  exact packedTree50OK

private theorem numeric310Clipped326B0S1Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked



private def receiverPerm : Equiv.Perm (Fin 3) where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem physical310Clipped326B0S1Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (chart : ChartFacts model.core.parameters p (pairOrbitRow P) model.core.orders model.core.signs)
    (hMinority : (1:ℝ)*P 2 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 1 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 1 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hp : 2<p := by linarith only [hL]
  have pBox : (⟨(249/80:ℚ), (25/8:ℚ)⟩ : RatInterval).Contains p := ⟨by simpa using hL,by simpa using hU⟩
  have hkθ : 1<(model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000))
    norm_num
  obtain ⟨mainPos,hTotal,hRows,small⟩ := orbit_chart_cut_facts P chart hkθ hdθ hAθ failure cut
  have hCoef := receiver310Coefficient8 (291254637/257300000 : ℝ) le_rfl
  have receive {t : ℝ} {a b : ℚ} (ht : 0<t) (slope : ReceiverSlopeBounds p (4001/20000 : ℝ) t a b) :
      (receiver310Rule a b 0 1 2).eval (chartPoint p (pairOrbitRow P))≤
        (receiver310Rule a b 0 1 2).bound := by
    exact receiver310Rule.sound_of_mixed_orbit hp (by norm_num) hk ht hCoef.1 hCoef.2
      P receiverPerm 2 (by norm_num : |(1:ℝ)|=1)
      (show (1:ℝ)*P 2 2= -(-((1:ℝ)*P 2 2)) by ring)
      (show (1:ℝ)*P 0 2=(1:ℝ)*P 0 2 from rfl)
      (show (1:ℝ)*P 1 2=(1:ℝ)*P 1 2 from rfl)
      (neg_pos.mpr hMinority) hReceiver hOrder hActive hTotal hRows minimal slope
  apply numeric310Clipped326B0S1Grouped4Support16 p hL hU _ chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-2148431/2500000:ℚ),(-35109/500000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (2148431/2500000:ℚ) (35109/500000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(3/4 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor0 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1911923/2500000:ℚ),(-1529921/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (1911923/2500000:ℚ) (1529921/10000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(1 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor1 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-6312193/10000000:ℚ),(-310279/1000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=receiver310Rule (6312193/10000000:ℚ) (310279/1000000:ℚ) 0 1 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receive (by norm_num : (0:ℝ)<(4/3 : ℝ))
      (by simpa [Rat.cast_div,Rat.cast_ofNat] using receiver310Cell8Anchor2 p pBox)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun k => (1:ℚ)*coordForm 1 2 k)-(fun k => (1:ℚ)*coordForm 0 2 k)) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact receiver310Order_sound (σ := (1:ℝ)) P 0 1 2 hOrder 1 (by norm_num)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def θ : ChartParameters := ⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩

private theorem physical310Clipped326B0S1Grouped4Support16Ordered (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,false]])
    (hMinority : (1:ℝ)*P 2 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 1 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 1 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q) :
    False := by
  have hkθ : 1<(θ.k:ℝ) := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hdθ : 0<(θ.d:ℝ) := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have hAθ : (θ.A:ℝ)<3 := by
    change ((((3084356037/1286500000:ℚ):ℚ):ℚ):ℝ)<3
    norm_num
  have firstEq : (1:ℝ)+(θ.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(θ.firstTail:ℝ)+(θ.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hkθ hdθ
    hAθ (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  exact physical310Clipped326B0S1Grouped4Support16 p K hL hU hk P chart hMinority hReceiver hOrder hActive failure cut minimal


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ))
    (hk : (291254637/257300000 : ℝ)≤K) (P : PairSignMatrix)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ) ((877/1250:ℚ):ℝ) (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,false]])
    (hMinority : (1:ℝ)*P 2 2<0)
    (hReceiver : 0≤(1:ℝ)*P 0 2)
    (hOrder : (1:ℝ)*P 0 2≤(1:ℝ)*P 1 2)
    (hActive : 0<(1:ℝ)*P 0 2+(1:ℝ)*P 1 2)
    (failure : tripleDeficit p K (pairOrbitRow P)<0) (cut : SmallRowCutAt p K)
    (minimal : ∀ Q,pairOrbitSameAbs Q P → pairOrbitCost p (2*K-1) P≤pairOrbitCost p (2*K-1) Q),
    False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Clipped326B0S1Grouped4Support16Ordered

#print axioms solution
