-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_0_part_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:08.302888+00:00
-- url     : https://prove2.me/submissions/c7df2d8e-dcbb-450b-956b-d19e48bfc3e6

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private def tail310Escape (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool)
    (i : Fin 3) : Row 16 :=
  asRow ((fun t => ρ*signedPairForm s i (o i 0) t)-signedPairForm s i (o i 1))

private theorem tail310Escape.sound {p : ℝ} {X : Matrix3} (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3)
    (s : Fin 3 → Fin 3 → Bool) (i : Fin 3)
    (bound : (ρ:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1)) :
    (tail310Escape ρ o s i).eval (chartPoint p X)≤(tail310Escape ρ o s i).bound := by
  simpa only [tail310Escape,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_signedPair,
    Rat.cast_zero] using sub_nonpos.mpr bound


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

private def supportWords : Array ℕ := #[991666795490183404019769677841189302104219635035572317571539226267557758840566951099542369843125358160607164606358585772263408138603925266975199805006560369836358484753204669371660422693193963472075333455389836211746544865750981633589213496021226636804598596861280177152488331774512249542981437650304896603858529510952133310440469375470596841106334782815850066876594283362776637889843351405474228796081991806242365,
  464954574188442432960150739957600563020807135515581423138562147134470620124958806338964755639821421389279515198909151004137190045821537608441938443821210081051363743775424164204709497065223240928235849008001589835149496746011284995283855294138419505245002547578806035156851312230447905937937976528758076478511121309198332180039518820579761949484584957343637908057615844537560087885468259205514334489366904523219557,
  991811513353891562429624118933118730662642959310634801250933087376670794867904855402811506175545718430445518569208274358622573865555199971960818892142986433306048006671202395156928573285796173721354588052560419397721882603057193260847166788170151345567318745648227429774845136948334761487541293133105596512979787662242079079952009559731405975544361778329617560635845300251327737397954426025666332280874847467002888,
  991890803090411860031033326860159830781164474403842468303880343436537227066093108814935369040503316325565807768076451287720589680436980224296480899137401322706331485292016888152878993026236391469855073965244631884292220479168659891812476484960998597877060431050797635203951402352045903620774668009542296311737491943244687085407067740699589939710460431201366739086808060610795822420320532785771461777226473768318911,
  974144912235670432977480397435880627321920875261868846916770503089899193237722026487220067158608943730104042479918885289395573596795019841406241878118544530595284309439599037963177190664303048348024464898638706067592986902618403824596683723420803400345735447100713521432522028673315421336797995352447449445532639692416152733163215553899633577641180508471115053793847404894010607493070195472837672905019527239782477,
  460750682561424636884630403139442055292380086438192578305401837200971222828878744566348257158591460034724972454655749254329441154350200881327545510952724435309200906349524869799503831320072642320146875475091107727179825596448435686322129709321492090906638072609691959288858094012388223605991195894192896015717129036050032695681800693953038054356196714316067281940011884335691635121340626596700705890691456161724502,
  501003127882035443427392325520331113076131738495655805565106267463425329449865738548493938044747476971458125304918653814866968600533424113827502364237709967768331285044050559595355522227704538404049019324923678535643728224764071093053722772637269588625428986701518861142253155549947690902588759654586558146392168930041558530430767537138001499331745541823542122092598692245707953887717672323828380967654930943643980,
  826284742915551609122345364244427049730796755753263243180551448945121663381486126713475780539679670465555124148352954671064441079679118485459911497289409800638913051263588766254274254272008494119909106570328310143323231499381847924574439108438043146807611882443181143981993245030712770572658890702083005733442557895927760190722560134697379988089953304498119239714191788366221143034466051677368760073633724373690317,
  959200790573268572765445564806626114322638561309747779125828317082473858824637392539259950642752149421743034276660042202000448598929510826989581344990490092110363002237894478557733133258115009956339653043849429184051857721893611273383800970454000268574112012657389805212967036450448039650643586423018293883957035390114116674354501100210967653321029761533331417483011606881375574155128290878314845981057013119816473,
  497387452214875055396673349685740336315343385217732271287908655912992056798870708151336331774289279945294607013481343073800656187098722078118982256014856166015689514912610360999866485462850109950506563568150628418089408361018868580776050241913127081330427458995394396720462722112609573036050861366827121432534323847597525584071940592939106681343599469665587028184261063769154572356599530742005544891118970115871598,
  1121921216490845679339192570849710199726195732408100963167412315191802919453778763627704816734872574799020351412443163640710142623961884665680574767298538627937914674792410584860384456436788706303159085658196949286154571160792164832350107979193241646561947829581358193119165063896881973073471790064287923961268720144471236249100164228729417164404020466789716541622919861870329089950845250761615504045809732916911021,
  493606902738464742330390717986983923705258936092956521177703680265862045411894998301747130166787919298992955554849714771058665878238786646130750980996838216338555029285251525875610799826969863677979734627886577012399277562644901291398561692820612189848203614123078999878211282719006894701571630169256998603002929222371589328239502152862321613720170453880954988815790708201611813522768517352407473992251925749224930,
  509758703270886102289917713505482230522082788979054309228065104592122271061289429014064393693282551514122773115812603738492521380347531883281031462416874941156604333892208989660105897368905444972234686157084343804450764077009401184851063955348650898761087850143127821338605188018977252358884353642027939164840780805492191914254924288068281858848221505557732066328203238492187219569198083088488555272560254743622483,
  959910180013377656321502419575757465862624947341107902826175761473060275040052534150297825119336350677962898053149567482873776963752957886052722463340936050775144103644504490027453220451451683827967477612209925881001205596245091797196656890279102290965764132963731040654933688485087197258120368738667416824446834385264636324158627889783528162630301928567534774897080801290888945752150596891975110916748646975886156,
  531611438390922821997783111175933242673138785096304388133860945987472131165710373824282079390578719939844950042951580988509725073828258986991471150391312339931074032291652552642953999085551621298544975384865138325026927796642350038866737502911906693840487749386472911837264542187728327880101887666724674906030561819995661237765654792279357039748744040250319503911239294438484530012640086653164611516883561841305830,
  1036967149805958959418148395716224819952340108977299555342953299938811256705333198740105798710288806898116418782242758761840129437218343495775366943383357106763311171953877281807454120391985922651259745653938032177728719542206142503325642588221351009577865652910463362495488139586137433463440015112321894125513673327803483546519965352178159627548912452704708797465548637607060192978279601898231605437544064845695093,
  573373712031286427969692940960768349268764802742012092761770843285336315392908425377057220283988023287246571112545084596029222533717426893495392761440005288721344237216474747156146578353714364976892387550421974254616993694173399410927080404306455883432977804410258946678753358480067064166605730990630689795165412172616186696124079378398910835767920772055468205650680323541589666279215484301885440754487577992568982,
  985658361227688999479593424042308729154797502950919948500359556759860094984297987763585732877254825578745444044632486518133312163995495287522010877142619931770817145306818813540255410870098370317267801192517763628649640803398584289502059562767685355501292774932856502262288616857165751012898839704703321536886747157337773046517159832355172442338814558713947901226820244871028455280648089301346821194599154902214622,
  910398182874997408519696941649992706720202735583230699789074143532998532554948437071248597259031335086840549636382878854813237118624583088401756705315881125689516944032183396147492295882318321871847288657251495433628681402776839959073588445223851827248532476011320389178148549127460015275252078612846335941936338889054531649100369479967133389899917050665702779125552113956585872148336410613024310197739650915245128,
  530963406770509968257090616824942228459422392406323273495499378178355075246395042943338952871416097658599643323106784837958273350154832596499351472367024136687161112719448526539789636629013031537690578161721471567635777849256941206384875026478125032875980098323910862424072295871259874677331500331928448918126688802563668357298969201191352355924001160789296263046011238029006210204419137836893613504809886570921701,
  849287645220450546070682876446490777703543859111606673898309307871991121300670860572735470198067047694296028228215193363766404451813980257318315954179495088014147839614682356357944543693086689544603621862517854354188142955450736469190068595814010650984623995133777578230717062225420066294987325980244155119525715420215531071243246249847611956526777051978979784398208256317962163604413035328853997187786912506885823,
  1043409859146721291251181826273367441582839779533056177241798509956066069959238727766844095486625785975422834890512201133852215167876886653470751596270695755989015753677357663580299224734752840674380125670000014797534761014779362862539732066943819594832071401691622334701559876979949781380396026180850655508904391757486681609762608991138553436379816040671567790931116582301263404040853884543455081505869481157596298,
  1048993139930473888376526817028332682301957877920711954142712913396711775909237206662218712455293035257035113782533921645320523916783758380306133886609177170879884214841097330474518319013740364253232279017164588198101006479094646722745463091624000725911473730793661934386067449832940355398631544819896682844290108968806551264997701224466193189448797387518408721611901218783941553187862098331844438665989757025302729,
  757878738462035668296531697773142754246795030328832087216513148074395457840391715838075714292107017161000807704638212189377898054977709110239148844627369268002197090304196432695846529620338441704015386269062651577185100583960600007076453519469975174321661511916688457105177209733076643845273901140647529471525112412125921020370213971859697924234233995698719560435745045264066603972288106833617008924511663404778829,
  1048543423279135738959896195111281570479230512504450582365438191675393748103410489762467482375552570112816918308438079008534386021864225646317351292954148522427315324397895839601230168689282900088383477657214705602223534998860271322271503565151618394701470088090172100661673726815853619836273999300442018776285787782480996752586666990456026726079101495123669798272898877519164876804620183250319100145817091486672278,
  614285119551802161555622747174255202373203881278051405394521024449422134580714295326309124906454721052444273746236238851980774803678581474130006473632602644362415401221330960900585703487659504614507667715852543791691662387362696792315300700207504963555380503228056977214995726146017394575906965560736624888984760001533446717228818277287104320403797634117287381920609566976145030158460779392177714834571381257137293,
  614286293009645105581833511841616115362518708363187579478825950385827068077992515948949357683496893294116565028952080887445682831053829641435551167071679130813729903226292569183255497713353426526299492534237255009766828873539587937715556130078754909194536481503717265640148329717757863155588056129370809040344265174048705566097746910950298390770408292827916624796043706038746842852757353028101577352033341340359332,
  853691995318928886895466097463631611127058338447050574338639910300551050971689267525682371144409800890139114870836622024061720789508477476140457060895998236341928643357717850233671644722762682730163397638624167911593566589583638438646843351704074139413833505630973168120633369127793513905153080690143670936640724899987777683119730000543200375391284895440384991697420305051072651386326213368880906145803201455305579,
  979091689644937181483788962413397506851218191522801986433805180842876183172590982645889716610231927538031902526274591791223646165388447650193672687882297346346919705003366964987374748590247086114188094679039201222929673835105009671389691071446971358932533702541827197362002649205011256587322131444118431479492543370797079787770624507788120651214184780524080631273494897795541962567801065385332859659619312783777824,
  608297976724884597218683586096021098762930671596035105711893684925848289401079330865382583638524576720698059063818431207043426000131593202129730308476463639002339320699827793385744940132869577915718197674372095339444966509476547806568798278981650125950515606613064657232910302538587387438754604318821582411022006799193138662959982918478904208769279477072092676832303063742609394593289827534937381277143077260521228,
  1138741088411827640775977307976494945032127816165087206890528184823669482733799220494769569393587612331085014523790939802134044887128278634885965973074313216008295688699049263363266974489137546138662486901156601486438056399488582560334619095353204976202378904904737718033998364858687746111781937995322812515326626539835820469377184607937772914520160576034878790907123534354464651363799385402983810959257872642295433,
  698343694469764918003977397092477536256839742857693333637849176248528215111817485859937332806053292369271206440852989416643825582584911513304044086903696024946724942885052604175326140729584000221757278693754010696256302539637668709485077292883089124311803990335589893565548970400917744270799471942460970436278895588020641735747336018916837285000470286813439364137662402763675547732600878359525331896353879352172689,
  1042191636757308876232921783446645146780175494664322343745453000631125845931311493977630480457848259871055009034162948658373454732209498309751651152420343842586268023466494193958884003440394735528301957773996398203564807083217911779936035787680975795530163677579212603565549183448170145524075301104548486080677184917163316047746454990877801358212604068798506406006151039690721043248991694558456809799025265932221345,
  1063773407956026667515056473480733816596548535818445114082955219604158278844860451900060592233971313091560539431734171595096866877711837152917368936465366228748786401866316993936201311597259107097140367582843056324804090715028820449966504564676266474758254645541812078588947449652465823784319526374869632148633585656061956909688700765071568206316584794876908126503095816715254612883482236907559802103580277049163654,
  600386124217881068189325707367262679901207927737609612929690157185833489512790964470341568823197389403994368856681575875284390006105527126643889250001440726340379417909552058108535181055449616550060096557291643423280989494893002537909229170133357842387002431289051814796810740801371015416844023519194737083104369640471123206341287675445714671876854192022099235209320118483281500898666321428697489206900335159515723,
  1098596534755530313907474234834300624631072427804921468510467653412402109326144527006549784049621874621210628794800370539606291143060177205794504629158560055265782021798724653174582276827147775877501698169326543160300415560715258330710328805212179267153703208319980329017757835630096408166870056865347350655430212435458920630932087779435902741386759173015847975950795587441171228370349934351675896924659824472670650,
  760662849699792869863279239923776422478962454814196749317746892865376300864818104494181905741382213920776236135677492604273210885543780962549299776284677807479904828064448314542979603705526014910721531305485062437208240011351068751743235064907306432774865850556077722124992261738018962919574592282818513776796815310396984174214651647400919854418337698077630845796595008574104686240443891150566242047606746321168838,
  1068181205753197251934574929105100164296832834411142925781275615701196106840650588446211566171752325353917565054316283606348962412322364025496600382721894046908590190674074128175851092970627936659999962651307084447063006284800107038516463920230174069311329128846282039586982366352896783354746377067125472378623284244550406137838713248837854809950850737441671599725066283473290336306318993550686854728818265348430652,
  615205472582494729349127919800971187135201879633944604140220359294365037958547537168507731010270286613821615645339356029722066143101411584363405697349952763895236868970603225625741123463037396181508722561131669629150579311436827722522650730145461290894205303098983363295830489573581283339827840991908734474235143631736243568290662140320947725365414685538240934127775677164722806994932227689119865796783494029919601,
  1124235084252601511735196551603506899327296278323814001691840084950930066486249452878406814722187741006796304950320595944105623443781188021348999076603765627559429590584770266202559214923823762161934989273369735077651272291938023141470639415673449240965190079859165558474021032669452270999935550376190804195868842351930324229122265311737116983044974346991255953149460163344940926987644373681158628410234343571247893,
  768342093767771536515604318779282983868148137263403974082968686551079903540589876998049355463199007725483750560321637350037355845571929344354128517074749536977791230449534126366463109286316256624001855630442783687727941628671487196026666358314668584103499228344572111904529925905173410470361020205572708840034545176249657510651449950519188336457268156871011299083370874338266633469227570815086669778201101033717424,
  1062254954622795927092333273284287612138393486118520777710796119397294672371967504489470262753725198686287537136596737344019522477876279579685286666149104554522203583202507700175655953651711704164847111242806353428351579363768304192033571717209763238360693171903109211264001911218499110659110498337482885981248031989917539300571561991082102752567771270279011766208704877946480497215765321592243193291572355241437598,
  627247098675920957379668227156269528866624039126066390292339523250950457470252836604260168097574634850264430545274362274384874861628542619139381916460636758740270012986360101144206116018582729514724572284068381850447706046892613162291562424903875489850916727278042363237742090834245949122922251320760338503155901861059941235817710173843440033540717550657709191044120002959224857880588808015490753083014219856699603,
  1042150823857142250358158542670865799899245833217149974908718582802073176869135942555312298278057623349699130382837427068432992004194654803741771624561730688004375273284116390837183091941129562020894892688405904742440621594726382873177901896838431441015285983881953159774627258533276246190256833107342096670706086910532188634731894858566844696648838555366655112831452147926844134372525688188524353326837859246723606,
  897288671558133245205931858650555849713364825063968347494407862000919864400162612847824445812425160421331775179787390167124829677539235403959995714370338315505034295821117398657251069082492534383419078250969050454571878336592482222369873706228563111599365233070111967193765953241527191744774922577475348962959101513489958920421101271743414896175963720256069968709750947254926225355199840625818555186917969161219725,
  1215990972714251850167296279988457038159705661864168892492792605650298427986585377008956418477239764197949756397065003610229712404476319583399748887732248852572897164190963418295343881326984549541725389267141316938605097330591200854649067754161331593265220873828851435516327091199984666826152793654041539866155701040402203409421144926074831440947794346862831743085129143128182576805065041042638454000607948968531171,
  1137724591896304958712122075677234777164999534211118121254773179775054961820933525958870005634509590633512295175514678647090422561305355519084748498119501236909438152966828885026851641298581783258248032552683650616718359260625435066112907463779084235463319508270963243876656475175744779463901593640544097283588623635883405025861457488859003178119051149351525821042120729995533268189074174262596082758017166501840966,
  886781217087444487432732559741843390041884866579418423982457367723330039147395260339602575997777398508211939933328066948103914928953883111921602033923883442504529020195151829668939344338272595418768424672733046814663870962849947101433639079333492212584801815074672404019388110971500723437510841720217280420592623030853979599937808279582868173086222140817713743725513600612706705031436996938459533549366761534674022,
  657291701178654221340680485560210868269223994210844869231836338091168032746400286431935985981049237846026508918205934916240164360265036880089302830886178656589324473736594537844328467185767899541018460770195697158333830972754811444166670960867371132118797519600321329472004121539921167149638430530372841928003189889979164441894667449519384190730803488994658766342205901035802764317409233808694297187252256303249795,
  1056049186866508884739321001312460007012274057330027658464779090855868921980399403428202424688897466914674811070389456199125223003302774110073285903390408590955640528174867798182196471553470310799475567193967469543232657701698807573810381828385398962472247103158227561632599008069329552499016275534359270772980051097781897999477765939940702546245776276877685625305348790131242392893505870541690963706242257997683538,
  1083956191067209785563100541889663848476216348644784034091375517199141772633103409142437964067822727175288446874980522079744490881240456629677533440918120302131469096103393607662646759654025068495157262202064210357850793177945368285275029776233557139434107813799421456398605774431867793111070555804486809374329917174788742886306760472323786768050008748307056956341632625756300153089771643903617908460089823517641134,
  817671076338117934005062008684806533192254664958016624749282126062680752238230855268455954595900202347340711872549573249567731579299065865809212608996810305613604034964831185836941139545414658684951252993788800803720829661216418865420117641580329822201359668041608968544584703370039705320248902042732876755041736586310725982806198716958744006531552422038944021468517501094218678841671796881639251582224994232194353,
  221367311993706983616844854915161329268128634504073983005586064995998984262331634301339195304694296728554371345165986886328339831174945818560989186271785045972451893952872182007804060039076849224369689010460886099642518939895718298307146522771777067900836397175599663894354897227081114]

private def model : ClippedChartReplay 64 843 46 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 843 46 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267329469147395514153745565571245212015575755193602916657805197797766897546650851211008382613642801195131579120283495042649456927193320732879231937527834030186683441582224200099567967241669486385417999995555827580170017335297850631042652205646080 (-235200174988323027/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269409863603522896050559418211381578216683774383282821380125486832041809575030683753999410772880624227072907699619096295343446498819776825646782888609476988423553159728861220731926670760938554127893505700363348783169407015358188145375828678443264 (-29418741574716279/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269300414397870440517155158383697906920924704412628163330835946776646394114503632645549496967757171847824860596992619950550216305357662741078904052176128437869595866382602712272777632714921506909892360916997020609290266375908261010060711179485440 (-1882736451231608949/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269594692628584144270569507686012793629386748775686363215477535658592871606287042482675681072791752583962086159949987048375847970837168701042946243026793766076956133254172100946236380445204750683226684097413500065473519951354937203202841319997696 (-941452974832671153/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266372452794688983867271243744307109946458651419154320854269634294409890356069867229299044170964383450222613078119194486688683104624049235603310973587670444583534238654654183503680828525552992506155427844226143640794166523763115926588719517040896 (-1881050301621883833/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267649664074830652463827592688997936796046167264926504738887645077352315237069453625055264059202492413908648438507975299364456673211794983111083136288318141207187834961810226738906611941402896260799257651326189242699649458219675256758654487187584 (-5880580663350903/1562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269238110138013389316891589477468622122152443453324400953143642699608768927082226110005446061606078242661926362707324555531005055108257990765858387521273397206730385938237286268348507931087569300645562868919569659367498758979274346456469731000448 (-1882700584449951561/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269220424271607275353086718051167880594609325047869465361576322388449659571477671291255591113825339852739413236200746654152663847765914960938160519439980487310973516260692785853382473281961568681451260026029122264818030658163902920846679431028864 (-941345202773142621/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269866674686037573379999526792876194668521259876717948507381997997014468676088378825272303044430542395862579645987160478575239986853867663313945447347099519269186721965022326517504969145552918055330796943115014306657346071158762551253802762326144 (-1883062574220632739/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260450578758076017205219628653299565081843659790691318834515932494754188896236856581539259462638493040908471395459089236866031404036820769331896448575799960587161772374947200460365515306829418302353640550267743476390145289579858307713970350710912 (-234705004123539027/62500000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269384181329183432047749317598178513107562658325163938610127485914466951388435861125910753205914360483224662677530223479474892606928188215411747158483894536270793825841433270904550138225805070247146654516092833954732600854381182975811743723192576 (-470696175248218683/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255022945244368365925832376918336806786112942237580644887234100190310870835478498358006086085795950964785208345222711654900299982957426727929793264578330289833361139976638947401232039116296281434158943717313780517292072773939471468944799888736512 (-374902872607077363/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269384181329183432047749317598178513107562658325163938610127485914466951388435861125910753205914360483224662677530223479474892606928188215411747158483894536270793825841433249998806600383461790167277971199457925812999324132329112993978677717225600 (-470696175773618451/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254168918458332410853323768953744458273402419097136550488176217158878950171194786483866557472181793344812862117205435921165170689489387760626241860161207970823777560447757538040132843783678148891957111554782217015618683656219005076277694357258368 (-1874022455319560541/500000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3260722118017696518954928510865055390062565215293584135564405857900034581547622121266354505044927187674976797434658374232571121701597501908022591579510187472151617941266110506599518333276621639301493935934265578096837341127312942390841109636874505 (-1877796396832043883/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252215711168126269013915515183289815741304537519861386973661713075030490270550536775698287372531935540220157679103071841061580953557234057828637807436215765190220063293227408737480509591996729264408781081477549206303108248309212087516502534553865 (-1872897640779120099/500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269629048531072543658014693339979430027612305488731883170737189053545683757862344978228021903984866647884069153025476017450354833756181148695827897157091605133215634963171393023258109916844731563276785347323978869353860648615377586701401990267145 (-15063406112194869/4000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243992538650365282810645914622020564262277682178213360986034265404765903643936409095916437295935512190478374826062876054271489037751732691411816060702617647085121746712478472374505300001337546344660926888251236812975196592739911252812083734724873 (-4670405193524287419/1250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3257538870440074779572666402997941935727614892946253315047564145208307285090804943817821472623252024975813631638381736695423716331608775028455759213624991675256844364549754279476943892884794669085878558462321983547695991512344115072411787394199682 (-1875963161041170849/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250915161837469751264772024163098403667841984851425978445392984230203748445060200549348455116226999636650461432307894514984258885737158378604971609047673042267706393206602515799157283833567533086892409485378466554317384469598304846638172150792322 (-468037168872506259/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265276293734558804683523157537262607950645805611992510642716491419026350237929782442806555693379864849149099661410287280925019962057531118072143465277972208996777168034140133232587092205719127128502230954650025864891229976361821002010107779645706 (-1880419021911787779/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262450149586135480800440928983424250414334340470186957483193965962692392912335211387044502527327661646026353107204915236120372202685052259852627641894919102183778093302147981487866405590786716283994634046171353887468819329755776818912512765231370 (-939395758374404919/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264831099583438560144617207304389223617604821501689692898070160827154682874561298659771570761438795385862871676217565409170748469579281146581246566922073995803039342447159278850024789393893532952948720947878660044686063629418762653868162921214082 (-940081314276062589/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3256643741596323000533656145900957863510912253469335210844827548846262040145272311964744077750710465729103143549397957616679846458036811587959988913546914936952153046135336841691607681197887008336030561416869489750722337169847607542813174827745551 (-1875447676638915207/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269394600101735313426351346227778488909470840014857289775830588938203215292085417327123475546540411953690234499143232796039975630100320868322130984153033145961223750667341459286362722604542200012717138205030062259168493834382052688005377094746242 (-941395350602761827/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269611935697156516417492467567030848692432747742664759689554238237475317904604404733496970273158953396403564483050594270909856004647031652885332456917920807756497431652929239944358821659556303308277965585564298863611837067321379340051004098773263 (-29420561050220511/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237043634109500518311005078714410500356478629151268272187728341376765904441419518810260512257998978965358739280606697691352181269953150727434866585031475765286822216252513994430079589774997848753022244302439170545053307743710381146671788223742081 (-932080145606830593/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202818435122998959461983842521487386126231791346243918987501017226144943204428320566797049956220058181392373033346638262193433066598965506477754220991206391085382118959956413725015984820057537343530939291386639349055384503375305901856128638025999 (-461112656606497347/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236214872846901564466607420215139283450705552599984464133908409871025234842249919569870657807739169012539183630103135063455873132747949317684205691431072254633100689262732331099810370154926650694755690130839533564976515682977185727203387485470850 (-465920771024265963/125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3239209644829068768610492891489356348427510843813950141836972629769542499559493453961423183637628347652735137537084748470401220716408778807595472532683813313698696621057821469957289546264950044882643702237897248292011684939190920867524692701774097 (-932703880169591571/250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269185912087530734956446461604516219419775316325098930877217345561105788246085203401787140387096361231881216799844025977586894480192412783157344379262674935270981617892204934574863787285453850214030633502417151146373797409514645170607122122965257 (-1882670543661611283/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260551276194784970450013748821101956678184010582577354834299842931201915353734396909523664015851529167043045593341310150840595021039531377576104547632131774873902426590184391324479995173167722180589545088355655700701873967871195605695038045544577 (-187769797239826761/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263228952834351070504038793951891852006159365757552704162067484995749772519281449501473476726291816393054227959716725324621666155376317760848129628931050201917634824190514323081572297835418611386372875655671999710613179236573454153289167353577743 (-3670390601273667/976562500000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257172181740128977414885499658364245868315310110345755680859723855726966302723558873529698409626188263037472018917043904605151777785060909486404028052113078362777459487209396380939862460352555607694229036067494931575923698140361471750384016851215 (-29308625151081183/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3244285722909960971443552721710218851910476339700243239253175340490671421676600663073904180282744564519447255335468198891065397725383015293415321109689374363796512766380797533926522057600339259461594752985538915084134030282871646590528515233722498 (-1868330913638331969/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252864904885802387734284819120163021728632280816959698892765344920307460573608406336917407245108496884827217696716951300171113127556163723940995866323637650757924879853936988457612382187907275291307735575372609381284605283749794661272508388245777 (-234158947424089939473/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269530747412050203577120612300205168238579273257674814732243317952166754167059092243165856569980584953211511631140223324753579696505678503592588221077110200312607554616971412757811676618497339699733933528079655055640087158414081078170893051396367 (-188286908867506863/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249277304745461717291363049418371266448653501626173967271768731845144790793444067862627398572036029634671154158979090327690209092782559551877011977206742903648150893944515148657719275088954985397001824326457316170956486773239122128475550470795393 (-11695034231936736819/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260367619281635890720927380895027171705999793527978420312270194826478594637916225556861812503228196683744638138246575720953387168297623332132586021515297372235004851208860758377061956418054559381286668731433849535242968749442657447286023615578383 (-4693980453711773577/1250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042015568409846068315851096463933517809112548821942903813000824728329380412740376268159519068959970861580022659353200637906610400824883099200138064155105720562330688307517156769469863108800476088508369649100780966291720322465095590839194767765634 (-2345486776992096747/625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3057052748410862778244655157680611546972367436190458410894521706926922799165774303760620715414671552195785145589855721118207164755259659112079425208016325690783444744364188862567831484887820581759243639436715233906438647948944108686477713767039249 (-1876026282148267353/500000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3131342269319488808930989597066412956283541838595120472768044281121137970186287482715375387167992041140791941665995298973030836285134465920973015988958217893762328859343863562534585489696429163462400593916207569043978047977324455088549129168519441 (-93712468513723367517/25000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2924979985618232841468878705742712348433047491822207934645255380456685169468689489065337276792911102006981356997898159301142183958364250853170710073219215574421508668020334148214932122718587170203931833777268132928313718452820496906290321648681231 (-1873648807046164209/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339302882220301154876201815237142491642079284422185791649942797300084590645467160022555210068836154309855638565341526592931653632075037179555703295256083229491015908222961372338019948885405740600033023847230591213464334027448312554977854873567362 (-372262090154520231/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1656828635664871115184098607567914191141817536209953790756767058044615194078230452369670327982082078058585970542588278391314832241711362022013808001997492376693274717947897724385496187992317689831547844465305095819797822499100894382863261572771970 (-913830266582400429/250000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269753136112159050915389045286864815738951189008120352623065816260355445232008398773392789208844348909013746727765706072396629514431948366779059115765340480589730917247743835921467232990358066421566011695097666029815602139470430270798406375481472 (-1882997144058248727/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245864792077847312677060600695562733961809694451109308360568469466888074632858029572913157695266098949887252339667443748227233974508965154295380674081647787128009825575864720636580736736432815027452831430022292606326061722273748691767808395153536 (-1869240261735615597/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258596401900970369030320635401979943058372657435558226869497258999726649922552847528245386384110161820623006575163263883060512804502065631022439364620502830294345313507909420174935727832259526896122353145930127086881055674672072115718001534107777 (-58642880642776401/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208485570170731314651215821598030796547059299292632120191711788337706269818995422201020886796582419347248381172477064881791867843098180582041425154141150336077015761438047842200665973669306570862941779212803995368104100238756980298094206488383764 (-369542838904145751/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3213671748630560657952639457483045750432327833586394142953199745171728255543551505795445280764447815887124643973675559417827596687353078502635000940351942492554552847064461002603071419330234374202903493812764064166255302783089249099237970142986516 (-1850700883967209767/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3237747474289208402216543450701076089965443503210391418966907275130078701776351135240931440226676189155805326739020499895532409277176769513577379360988683277111957061652237229985024140864529223389339896823703507933460809815689467752810989773291799 (-1864565638997314413/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3251988399597986739195025521481754434600541206538311942106543362607534358397672555929308791869294221631680642501940947916416647735427817585058854281964972961706586024057596511542369636230437974295472256821050929783495348989801818010884988993437973 (-23409584201729747781/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3022935513954924637248373105108087039737236760652262056603115119029063984763083149701913984026739213445827458034423698955506737017871767772076249327335844234654421971445556092017018825797358503166355237024037486939721306991553256264973894641680661 (-1871985265568535267/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260651921537630951501352636204059563412815744995362273138194358157592370341529660456780048845574225048039779172961567739517141650398858112060297810069901850160160744148462450373800745691625855074336019525015047904815630160760008129227216818745629 (-1877755961574838569/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3249061688247511083421391448590830414747093497099405731520339992039459131589748449229783001699899461402076804500371785822675434707063321463990060816165175681354121848838960168317320351526546213625569326196197433134843564145530915683591976238678145 (-467770325056932285297/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2302915761882458515392990196049683466775767476069222258109514923290868740373889401412127966113232575630657378157452893116462256848590839375775894499100927114640209326796433320112623817798757941786396265100066880037666565965884461494425748051357985 (-375393013171276490559/100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3168692474945049473835655625743579415695330606233745358044704041112879255272018851645617912731211394458095641565688487717756111009574135572644664724624788404875833938985171658469167998271249047989297388901151417220743120689393379449310096826753153 (-187392991096348285443/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425510228674994191875088905026216825744002251618773272190490804196777927588248674516145160905594893975965203001545175087860925051681712426771281827431371257803277177952266817010614484533091526020717710329381445401002499571527204304886187465404706 (-1880851960914619160493/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2379788513257472895100855022158858709304576676991060037774340455082746116986536721148573529490495124903272272067849212328392366885893662984095894677941614234831281511610090088712541738699806561470035651249684439597458172131279232102046328980144407 (-1866729826647833421/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3038518272980594263359858254895908649664630786203132187475804712993510064111732285060700224171115242761683125784847449723967492807816959264438266939753712951682627606482128835588801815002129455428917648153646719687981025829757024252085676319605021 (-74431465017214983/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584131795119860437437520939754126058556628500776831332953561970383402637824972346782549854342512396794175211909278617947942901635903940146433343166215354417513779850424961280018709749536024650713325080365961999055849436330038636124875180032118913 (-1882941139093644279/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2428064286578238452052234280581492576149059347175949307429619093954491991108829756950928826572695314331472447360032576758268953985908379535971530033997459921203702861661915775509949580439454959917331340964691414102093690661404214110840440125030679 (-468128729431898972889/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2165745849041451140482619401620182520144155080856497097826596736591173577931661255664625185686170927674034516287557970723325086881134347394887861349555077217448319555466431788586367162558672609488607472422782902082782195147766861202597274221183255 (-919837279084586541/250000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269003791943332867782376096641985054260522103412330409849883741106808141135711008879074816610417521499475971790606540643466663494307114599955493134951186736444277985858517681741932220733293189891171358937743235990280960876382228479698838562439442 (-1882565654714478399/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258359505060083354638643321513782798729124644637584599907414199623505355856470098722033503801932461316791534727584173017497463811899795894232171589713635066010427790047273686931671677681876092040809432768036931615238418415100886081819826831917349 (-93821789915112251847/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3252552862647888948950299446775285237487882223512350702053835937093013647205038610028832998778477766598719388205166674332420414551375649706031715642684515105200431643937621090179795950927106068460700430958764267853381311402259288121208336839246118 (-1873091797795927701/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2125685564393689687516823651416383071978923373947528705502164866071186507693551011141458679273460875398187391363014437932748086475742135488432769328215263510710032534735063536928351826072387557195904319292519951444898889161462961049030286729203987 (-117520639674435599247/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698432997102296735875282973920393909062183164171972352067074214375950665287646031596853057952028203575497641199797910397779952174714470198604486836427818605464287743354841644058773722823595276391621622671935931547235385614982416451904603722514726 (-1876726640283618911181/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130322948706925226184397145903464920683908472289846442134022060816439927872507664350250848458581611887297930375986301825948829590819531718554149058677751695957520526193923832560487311910945305172029609124685733729785139198901855407105219145662761 (-1879658377060466601/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2959952965957677662315854085867928775655458121608562200015147846165912590206715090680470893120196561529127160163233297977105742015814770265447169639631392662242159854972865869648487004628145567393749244038182034100836958077491196174466715257028739 (-14885328426139941957/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792991209481748859111975155083710154706562840965649445703115331024267909197450672991802626975834525586450095571764533177331626660594033771327600248945494026347629846646694293877023335964575513817944737091996067387645041143745396396251554139504935 (-14924054089620666933/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2898438996045409653471138218370862633843458900605885953882123579741264304054181488957551386625150394060883055030083014695485165615137470648418703893459638577877062647750929148241046219910917623656970347964955430079151206561760829095835457759904032 (-941256378456457431/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3223611413926160041670371620391179771764442812657495171843548438216659228862350812702849446574349587434637634092510327756426262754847657845539248228015015001022811491113061421490497746745482358050294623475513846774374824871106398171069508903584044 (-23272574196807039759/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2210820636824326487278676937388401237241794847555077102656396884802552756102390579742904558401098897357932013361842095159753173434461572042021373635238566665186432213921451206084959379900912592454260385943801482937946974426472690074940912135209260 (-469100530254470202219/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2830463147115191281702876964798900135560230531892536217830180065689030673829286656666312545181265440777591977611625806231868838674531041009772031519972955285345803385555801982541186089185083331091036575245031313080714704756660019988838292932952364 (-938680967889569612403/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2092001177843398964721561738467015898518822324799020436397622677907699507563351183339162405589049032845592868216126734949400449079033780919043014922673660258065314712035980549735794193625207009267588506505779638092839188652035114250988071556178049 (-1876584705935198556909/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390824609431897491485572204123649554219527086091081656155674439240720064185691143719485667434516270170448237514032122828684692425080639238727166267790076733537045305836993800711678897227430310915368204006661050835845177207865964176197420879335720 (-1872340837913334351123/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2219204440767898486170233699574618842237278839223432076954979819213996843267800447134504351678579132243231207797914345518009367034441124401079609187532669460976274530881994499012353983250000742454964829257146896585922920867361769442555770173579395 (-234363256260566406279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1541513843394775263888422209229262908935853992408762521726000553966937390513801295002774939823015600775825876777515881252597080879975195923827134151804200154918085468370902477173602025309050688635237657025516023153050679428542750931028144845627688 (-466861291888953003411/125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2748088450331246688805560763223326265007800883382104217775434722051878715391834986500146455473656271285302477809544866723117582625826298722079092435981364853890087611468610527839057485163566861578716689802726184859887534812799697771338006270189696 (-468366309035742423201/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2446943310816780358184852406544666047414649457219998328482920032219012151345851337506869110397878073324271702918382488184214642576919858369537286282277305078523549742322422806333922415067942183424783880827691233646437690383261203763378147366437156 (-234817913525125091721/62500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3194849402514697943332678915978133802230207370481710506227253902292498227662000530702264663968187778956569396700879643046811709648645557113339519889591241291560402068124682267196063409898034155526214423952933794406343946750051665764636925940891933 (-58740207083259543/15625000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256921297697092279191329418950083216637987074287211475513932059555779027616697326622292297071843890227775591979358885879338802854092284446209059885629072841024896484573501199856233698522317783688853404069614869007824675417064257928745325187412097 (-234450939990998838693/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1273202658121093448971891070471046889382401570800077023603673358433583949811865942680472846080357693823815781486340200792846702838120608215472119642985140851275998821423603202078985485255214261300756330670321804677875310272210336829141958276129058 (-940974169771646429397/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2825754278672871945629758241999594063343914568353176560422958159553500251825545538369517117500819263070518216363142411496442380417561008408688946577190434003000552908448470800468626106324824021055288290724335572584636491281310066882468496784728193 (-938644798180484302563/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1901066413456796739510433529400999998552222614251493040573803096441326441895727102308780061766176884994273092157617636027183342811627644970321027125904539191601104637557028273553087875560812395220430503112780719825847713205682317420688206327251234 (-94141897957155346431/25000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2709174673461969663177184130884351903099496352097461354804087633948521016612548095873861521238006600761098642014685917621230676979126799050789171787150674606216337045954744310297354772633133780674781244325687153520070292865473731469612414802633005 (-1880343629397912910359/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730722607873584763110466097879679720651560858034355675274528664756176592426189221914462579452867690931785518015760789940459841344519893968794338880990887394182569303574388650199347449755202351384131570399444615921674913098413646257874532038869293 (-1881939942835527244773/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2751603353486109720289176044294656714304036596658941197405469757795570826021803132254457275101186187890754112456808645235846772737094845162249032867936137817831000947901230313591517238020792180213054662625125860731836393478135875216879818455081247 (-1871523886464307382037/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078649688449781557632569927986898729640637799583306671749761184465601024587377006969539814784744819290149493584199780485997395700796188330198607293291671203764170203505991990819672293749294115475792990715475562488589180695231899025871813016953118 (-1874182645515723916449/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1147308357686086159565519190841463421855083804374298406995205628146450463970709537814868495284454581034849033924468573306543615607870234865365332367987759973834932792674032083741936603104308374707602256926480841883725534988085574741408715139871006 (-188286773097146779689/50000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2735711391338047180340519981714021452899027703194525765703744963138302003892434071361448538267344550418914330061425972228814469103348449801354489901547415726982100193380112742650800662981368148430731475638706577652511593934040353807067485887271213 (-935831004487885884591/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2243780684259914270565024062459627547097546935097569915109461281748249400644650319997462557938351890096940760833294705024430782344438072209909672976363832996510170522346370049258812441193230877596990470843586427675657086297784743053265449785393453 (-1867248029610381848109/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2429791562785667907131975381890515921189711743386020712625242207557053964738881179147526170575292133841959316457043670190116531586357595201331742738893571360664185609902575589284669600503052422207792282406741972657682020896288560414881354463740205 (-186425024648977821/50000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2181935162958130759122855671168003072544087099706050165437605891960125698527318658994603136617063860035732612287571637596458537845731533879315967364902574834587102232692837707880296209595314684036484391884244161115646959491523322225551189209121055 (-1873791980749604455311/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1490468786376785139968167482409930201051310685879574189886163352956475898597028341890570320065847401475496911466541063086703234897060307546354512563253073879339560955321376328864018941945357463685099912889259859271545517232594061676013156162429214 (-186730485198317022141/50000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1383073329169919875417503709186325710356936204413124222570264618296581661444906320348968777657355570709405223328219048546140117451178944173924534830267275294228239786953148340341947881027545702159444360126706875880164059934867777484961453377130780 (-1876083598438203040881/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 907680678372692785652376854334817046196843345657434908606556607008611748891590030544344827694374530673347415872028985679224082376691528845375846256220696645672133953495193244026616806820019672738372043353226315423665167164638126441709216285974812 (-1869467042007655403649/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 562778152770609908099645770124627197895237832376211523677167033349187548036998233981288379560349369049521274048070710230551432954512406035095214067588125537433520689020850238687183974632960273786547911376183991735349803685490289712410401717362972 (-1875450330911958099351/500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3112202489250917184456785662297250359261426927222596720938543497623426588224284508815945999907309076450720993974881083340119084862686151709517583747484924170520233142371594992189399265379459678711094067202284299421846621024980580946622582463250561 (-935495360994508713/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086029542818471948806935970834868879969573221840315517418495295037423243032028451241067593324367072846161022182873651294929563188581225447427123692706728905473998936950725525725076428240459559613937931438064999317394654549687893745362440371994917 (-937266240393937281/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1417349918752030838215778296252044424096274271432629888119854633934800844250785453573628030005334152176748810717144236197339561920304776465734976796182820303559627819124155786878495774878013817467190615028206590891928787832832040600846305964544275 (-469933564630948951551/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1619091138216644716588278554299785171116060458357940443839903171363355550230870729192728116594902079911063095938603851007612400600150584296922944834806256633627618637969148986436823560125044297462107223549347943476237028091892179426395363513106726 (-18732846140670645087/5000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2014189564826848616795334581855347321563183483635771155603432354395244189663536672432568191646387044636166242921908937005232236884175673593464949281264454990016686254828156741637119202548129783410321690509551446698796858610179918939386968146870548 (-37655432463701056539/10000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2974153961320652929097559535487575690642445060757944860183128663339638911230170583790159605209140692276869620404701997768320108025001797559108352039801500284940808070719420642453725973268395751995507243491060167946521621115157646990070755465527597 (-1452783590652669/390625000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2728600032086174988184637815428566799458586502506211740431814033885112430104859386784255983127538693629589648836374533043340294331041299338377710985626605322854336819393947623842583698286001469458764349911758002257124368721805232264588379932631326 (-117230281584285065757/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527812078216149462529489908516800225258918142719337512589344988755990420138853710467922340865605096376026230989478375428598231251909619252202319638944646810228816498924658653905904072476732113903783943318709671760250431531456279062965113016520834 (-186556608765611619/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2385707339803114700192321148159293702770185982710885484490786443647320138703685694475947064288143212369856122737588846586006095025929022787573786776093489911473531681360356920629998608451516794836683010443546896391288266527109959488577776589373724 (-374772102970470501/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2027887385569454693280405187438979063117057641415190714694218895805259689586205329455133211777299930138700401894592984320716011007122761116531660820973120992943398314406481567401042330988829510582988756114472202273524906965949029700789667490595095 (-940083717235105221/250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2635745665025292677357371633487637935221316316444852402972042226479970762101416233915379979226881791620199177386868159009563799659538119910733434713363042193001725601786670785666457823174292435060163276619899226727148324335022128236771789192323202 (-23506111527517598757/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2690952344457340972229555112748237515395075776654945675877968469058348680622257982723558208122620428610325742632068958832631044315534546212529621924936939269077137600897068426005034086248305311086889079588327940887580026379303629786140703267860761 (-46814035412437857831/12500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2469485940141425591693059419289868167837892034265019167551228679803778983662894744687221640110444689772066233780875163522492196000054661969398119444354166941973355569766312616225315230419441594014246515370151153928463933527832576738344681964150914 (-188070788186635053/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2411277976994365274831139109410078387884825684415671776407811510901439336382700636829028645248255769881906384325396519557154796748797664196474846778705051565723451846515922683486683507134984241760074360414078851352997066670902601441303563109228825 (-94125931913293771227/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2395437301254186697693732849396832079384507571304387517728577476627015573181949468962235521946915385676949259328199668768275729693548725852105631731970409781676487659492802705228146004705347579016592521963003111676857690773006179837842641827823892 (-1877148370368458163/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2130714653810375548134876368389915374880951667140166235989258940972377908393593916393376046591177023515888826644400572028247377384546598701222638185999303467664505983766754167168669763345947580281156758307428318769671948497907389641912696037748866 (-1869196829266190739/500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1912368307216557395697071572699413681695162670916878657310608777774880440375842145113407593840945799792969806444404926293424849424174295582903151632952416529086323403327673014802736825962764581506502337548491991944649492528529273428057051482718487 (-470668616324090973/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703995669257650620426939543226582254791807602825614081664523153179122050298749890454952642160874462627138061475816766172738537220630994071463133512370654109440473746082187502180044922098223936814907780832613593588744152120626175903070554681147671 (-909301353979895391/250000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤843) (j : Fin n) :
    Fin 843 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[858156713677737520751930, 481142864387224451273912, 804614429034278138822854, 439922858423689096567595, 305919837478315079993534, 285239055782387029748783, 866582678456310039958568, 842854619079752770500606, 846073377894080937984182, 858675062269776428708004, 273116680602348241540499, 447300006553775950072639, 435033480326673602446796, 409779329044011941369139, 284095375490448822003062, 879450165230591710208769, 858534403764511808911530, 854387292938644315075906, 848179369148045144639823, 445559977352321421277557, 855974019643343008938616, 856368838428284639527623, 271115623663934392300888, 858093375043475804290016, 350603255660353251834419, 880864673605499470011734, 419149572788210944978922, 834034535850181626167362, 273662030365572545992402, 858156713677737520751930, 904714118256697103145499, 225240678647984737834259, 960340130495633243716082, 814767791846510198475319, 232694369678811498045120, 388267592519463031371323, 851257018207892041829828, 494718441016744694449511, 783449742225309576649786, 767608604169386626630791, 466635166079338468170938, 853586697753170070606177, 803415102735322813143024, 276630227420049836996482, 445353334181604407690202, 271238517890724052653594, 353028353637464866012547, 879946283273753213681851, 446471722682235529188919, 836277886595315629423730, 863468277198824222938006, 395993036389448748863474, 881262863941377441426967, 287234132378995245626288, 869821613305944109642153, 426262629873159196615709, 275278065981915681069645, 858403116875278374591123, 281346774660080223472064, 434578184402415355052998, 848179909683274259139463, 883783168518057664241805, 855221413674435012527484, 880218136996815864065211, 874480154798558855810762, 441107106233991825193106, 853402860564312399470950, 873243628183417647627578, 274657632687417451931041, 870268297983935123919087, 852209097775585025348846, 852324716673390053514380, 811565266641884178365826, 254764097819842446881376, 896465036699922913567479, 857205589467659339558112, 872357826611099375884381, 467241189027064743220686, 927339482065688781779250, 820049001084930879465344, 210016403780479049041128, 812195339054894133988112, 394876538775438174949774, 389856809080946234949931, 908911671680086063082627, 221876292789663240636988, 827245179447070674739954, 244957492423805681042223, 837712532672414152721423, 282955334997430734283590, 426264989247802870189052, 917711882838676993020206, 409750739814344668952710, 894708687191168005387617, 881716324944549701783732, 234621225535058641007143, 924905034477175104073982, 240649185280950666209944, 386274105600818523091052, 913224317328116031739166, 225252477181489139375044, 860485132051533708792694, 875583625843635599960159, 233405344507772216787841, 862653377535361921405171, 345059088125807999416712, 921276610656267687764131, 933371474771547917709731, 381031446444999408373414, 231383335858001886492396, 912044663827027688028745, 150078212723245044078995, 862909361932838335967671, 802262254930818228803236, 290112418376031252722645, 232357680907319148700150, 417845185879471980551343, 627652978542348030260221, 359554411462272410538589, 746253742701285701592515, 746595469954011152064997, 756347366497608506346195, 835392890176555965151934, 1040878381845148799562723, 141634376887135354024083, 168113669442279288786850, 354613007781959818793973, 376520695990294725202720, 800528453385313687715991, 279952873852332456896051, 586460495209807480361541, 728598438643781043644888, 1139530703605372895957856, 565408563077949814859631, 136971404285007927076967, 1135125712697257306838990, 828085152845445831147092, 105273358409965704756947, 1109774286600837185500067, 562393364242270470615091, 198068317732007692357865, 461244753103332570771211, 1098905623355890226248877, 770449200292534049497198, 154943685083428632695102, 766915787264619076083882, 1007597641786538324521197, 751633669367426948906533, 191783834159953021741274, 178518769621318863583049, 572924170263670789310749, 711202207711055346674249, 1020629455913571067430469, 915436486887642967288577, 176840871286064905339420, 458487470110473742419199, 1016143690350968070628766, 777922009254144022990276, 540121553293874308914220, 157169401203084679405396, 1068966122549187339109963, 831906870477325595059546, 948278767336042343279401, 469521216045485137117831, 769585018071418607471331, 746221640346013588483540, 532257259237726536985983, 1002792751344617641604008, 510631011124516256744722, 183915395956528633313996, 764384045472697629001206, 955122905593568978039187, 228839361172626529458162, 723736266661286268612139, 179691146116332347794110, 1360256408020884104937053, 71898098321627365790775, 136947968320930693190292, 152863616909394159814613, 885282325783856079884210, 863529363248253035805823, 632116835429816069249036, 863010210844119020506160, 597134440701164608166618, 969521544350624189019719, 757872273446806470189162, 865309423945496624225083, 862721777767996601605201, 93310916451547242991383, 550089226311168996926281, 797555717947538988995306, 164695007667741269694465, 565906661643647662861468, 1031296591270544451941585, 632176134790722605742381, 150431206810707672793266, 386160576924784050533460, 346255297473213728718974, 749928914897475005314980, 359975783686425566596113, 671375556108087474761341, 177439509866125417776959, 461803951839998331498048, 106859313038354732740151, 292996267564110155749853, 567486087399078299027730, 335492612799994725237485, 133347774783252310825797, 584816073422323995270432, 702991877667786703922108, 488688319366149613270786, 1073422005762949613398972, 798103523429563011476489, 768746964692458625744781, 26879835509334549566400, 121514260967582302173167, 837862183023011270870026, 734036918879544602643099, 345447964020827684233175, 377987091184600602204032, 879680026783639832943803, 828972780809225492248411, 489244515488092226387120, 772781199105096078480549, 214465455728619043809358, 189913200307831436504384, 329397262942348268325904, 472842698343423923646986, 299230814564191821086987, 1118874800361583796986969, 1086401339909532750369239, 1073231085215619639549269, 275733215653608815450678, 113643207028588816760567, 293617586135143421707305, 1137601181702928869235982, 1153769176412709946495065, 903064123330353168363180, 128243282164047703767835, 94479995481194592183350, 1091709426378685717236460, 113254889022459528902874, 1049689188035313436619688, 77337709430093074309489, 1013224623188566958909679, 331785970886799758087200, 1257962205229100261345609, 18722981005017060660835, 175138597714764795238198, 1174912492808636007950211, 277160783703973574696294, 1143225093472922915084295, 57167418802503297079191, 1195407620888217399736872, 299428058370101326317681, 1039032496676515357958824, 23973584024854969249501, 1076365752674550796566180, 1232156759718919217639871, 1045768787010790347561444, 234862724271899098597700, 54659490619267370949113, 26765926497108954255298, 333020010390402089909961, 1237676926612652594687145, 47800058365530687858580, 355420519323108323203947, 1114357924232829389368607, 1138968636900261747480622, 859462360654105835530871, 10974627065142332252011, 33632273292785554905177, 14310660153138611698929, 1002913646026786960030839, 36427769128973305478978, 1000250396149586444064749, 37104569762303810283273, 853957057706838940831111, 937414931193959138157518, 148219986272798761932270, 865650960246137617355903, 160769464673343191173839, 912652183012889088384519, 174303646789147083632418, 40401150041185281583265, 850366601416806389936002, 870175432166484792230751, 858931355342635512724825, 806567030190725785045634, 928157475812554833323102, 78927950318981485390089, 139300265165249559099276, 839633413165329788076562, 802165889605644364349776, 22890506079293541481667, 936164503636883806828160, 226544988380429286594077, 918415997513931933722055, 819471800086205964348163, 837598608302533719783080, 29978775858259856876831, 218019854039435008471009, 34085734321961426126373, 615576379240770142500279, 1231407122422472846262301, 861487501873537212971298, 870511796978496049163788, 1054441369136346083673356, 2434348069695770188795, 50267328651145171713311, 306240598135352052580248, 284951614198105664301478, 686300978610444374709850, 771562560901803340400033, 80423702285161044055982, 652751261795778913935036, 208024388134508492075096, 445575672140406667158161, 530881766029920551842339, 95569883143885706813447, 357893102491349487066264, 584142254407071101614510, 18681206296655467470074, 647292304909996119218406, 1287354100437800717432791, 1076418988003392364511792, 500655049159631179709722, 988634987201006213047224, 405438523747226082549200, 45915535120577393644830, 686862721179766024587947, 774995030663764779683159, 477408564250196063464730, 483566732459343357909680, 74942945391748922164371, 438133000130408460612736, 54804667342905883286388, 424330994741006844499304, 537795064239263908016507, 475296524182156772438303, 291257966423905563522575, 53288665300490093089464, 454006243196630416649393, 380472293336227882829039, 373451505920904820098985, 561972748769545293170964, 906717970033295301765388, 972641858725514835646245, 790120274341731588569407, 648375996738910451193303, 25437506634536723122040, 1062411135727326315473215, 1115426498316956247819910, 294545240552448626001745, 94963504448843129139357, 280091243719366789605814, 1151012051075890532885748, 123933017000432490566445, 899910217550458643869985, 1141213857525809493641580, 110393791784058614994920, 1038262038403289237026735, 1187453939232094001344892, 60071001893035956961811, 1140469721881376056798000, 1186335929435223650204927, 275923882668926303447392, 1082805322938738430946083, 1055135369071707245651667, 36498351808387846492440, 1274772301474456622358004, 128289457056440495337867, 1275674916069152426600046, 1189811913002233028236962, 1255261557493742349690909, 270361631534738657144491, 1175505201793603745412685, 721960821062569498968763, 876073370845604471128870, 765578034019196573622904, 313151375768617373487698, 1232718714858083659891035, 39425438812598263617467, 212243831264248553521053, 54063830822801899436381, 499185418914362915535944, 499629167710643307542867, 741669612423911717926927, 80890296858687346, 509421452363880231427875, 1009013775618392455617412, 1941026486799976432690, 450160783889144444481506, 1578531359133498114606276, 1048454949129381232096422, 2331361423509579371576, 1368162383876894214741575, 1339137855320548494205564, 1088918369619920904287832, 1081158031712262024816787, 683792808440707381610209, 101445623133501105714256, 939116505312249865128585, 196842652653658996094895, 26371756531906952971163, 26359759817235622188042, 710850496969685733896494, 211127318983040737163483, 63778671885897909080148, 224416969567699124785662, 659249506407830043913761, 652091574693936901762120, 60739914144230125593558, 731647067746326313027286, 474568165615308769574991, 4209268815376902678, 730671018595761874796020, 832862622958706326746607, 245577920746835010250918, 796767413798057364990132, 343932972549733008354942, 1253004047506040114852380, 1121428084615652344583278, 1088601671235393941836855, 532183401325027188180634, 1113126167135538764592035, 1095938989805958207551602, 7087903189798615787101, 1032997840000283857387738, 515879578096914152010279, 734399873041930082485828, 4137210541257752037, 439630231999057553175618, 1108481497097273448664048, 798739233917909454356937, 1041562564080119040452467, 394540246665091159846388, 440568547744291210923168, 367470038453038280755, 1008467795510950286061993, 458893636392936480303, 499509227138619307761328, 1042891954427275669298359, 5942853518898156879124, 482072117355751177821133, 854859248605604956257432, 11283239841273885721392, 450266328177086754292491, 489285502634407352460939, 503943872282515673581911, 57895063676901670238363, 581056233995418675205531, 433108875620082093169662, 5233735547080307744885, 564280127225382903644806, 599158074175473284152626, 451012593965887370510416, 971476988709454333693770, 575645148923132691105, 330802710388363199242916, 320803500150450651399249, 28136394953614547149348, 224495661573369231391131, 836684234085972153231806, 357568671028111381463004, 48120019106079131162743, 44713404403535247939947, 847529640114352324611483, 3196882587770981397289, 669060226822530352441067, 832379050968360914944879, 518240544904710682153330, 488524119315561451903978, 1440444293499410415857146, 1434373621316060513317111, 1344719727841292398015812, 79527251129611421279725, 103574654162922799513918, 2697986877448431028266, 2030318987175175319771, 1408264308794445657405817, 64756976235835769117828, 1316544884001955684677560, 27214106086515947892300, 1521504819126165997647351, 37116301052504896482, 150728369039475093220369, 1369035310621283920936735, 1296091207520002870496907, 590788256436790279597, 1379462764956867867624412, 1341557981926998427832256, 1343955950665346759734869, 1221493547278282663961, 1454654377238555865355411, 1427062117154138095192753, 1460622455289746929327114, 1439980046569315300637231, 1394229705063067885683253, 170133462957104585477267, 4076018153354762130252, 240337981097557401256, 1515912447151118430398307, 67995030198381547896496, 34012937535419864255290, 1623605114537204981055791, 1578865508209019141784339, 1844438132651297241, 44542372306584584060624, 1533230805217658942037623, 1652676317607848905786388, 96507065888553127999752, 1588165063522313115851117, 159938708154685573288, 1658415165551719833665605, 1561779211733619977594260, 70564441040443036967037, 193733591292915899436, 1664924434149054735697567, 1265871066025961118620821, 1921676447786187212590, 44519239887754559983490, 1040976375442399422918250, 3188862163177970592370, 985783627034025536759014, 75631420089477156008665, 793751010375244524397936, 1057977824243651552993620, 23914608111103281340035, 1145418237423699253415390, 648906740140403724533, 828455578443603920217, 40545625342019882382495, 1398914153707617684941869, 1214920200795822220129956, 1356301256382211851360560, 40748123800396803696732, 13807311653773526148, 1388203242192510584243069, 33930251343786375824275, 1260520281944121946930505, 133206567126468158129, 1465110474430218586953725, 1137388355358979854717498, 50077330660176057281177, 2925942974593548370904, 1311964777375463086007316, 103911000628096893450025, 1180450626502787853215052, 1291947967299015532954, 2405223666277391011, 139939110946120533692044, 1072904356682002273414134, 1000933021349102648409010, 160572623203953728890228, 126635712272053232191399, 1143520749601867319344545, 1217507662893498671982995, 1143259373879895561961493, 6918274977140591780103, 1335721639793576341853, 1015973891175404681157563, 116273523718236251430296, 1108254988769966038495244, 143193160638923799277519, 1018892096766365733088696, 669765666044951705959, 1104436255422171801605577, 1128195643774277401592424, 56225627613626124464778, 615543462746075928822, 106796151360716600926530, 1521649294640225322009678, 1550017412628710851199858, 87580893701883227137291, 1269329614990783142691876, 106906076008241173204, 1340195480550560426760219, 1423649886604449959457794, 76085456721898204962117, 69303107793217174233779, 1360353001059794676220994, 139605001778064423738406, 1482231539195391695127321, 120814469870781407489049, 1332462046717619601528656, 164854034394356566871047, 124324683092863729598585, 1175745319682123255338275, 1104392444465460082605969, 1130690043602295931514768, 218326911305827168358327, 1305528647344257913618785, 1063290294342583178635, 1107621273266012408308310, 1164992520709698716583310, 1477666095503048167919308, 4291975711508051527199, 170699580908955293145252, 1411568349873925244921284, 1149894941681414833703331, 327849105298512647614018, 1628278264732017243616048, 18251313888334617915547, 987084145735952246762549, 1047284122245595058971245, 346098517879219770025258, 1153831704199822987960273, 1212463163036251204310983, 2338780507687526587022, 1295104309123738960197485, 361969295876378820527605, 1377903402314441470493628, 366668621709099151749763, 1559730992523711602512157, 1113499214067477906579247, 1625794799766833917528484, 5682056333614220099002, 309183487193912625933345, 1695404651363197406269555, 364695828319739587135586, 522128038893247807884935, 23774869654009371527259, 108581048353104184146, 1645613592497103019526457, 288931934174986795220956, 330377185023907660, 1173655900704564062410284, 1622997433880256678658206, 1258554950259799402605369, 19393175501676873337147, 402542026093445489380312, 312412639502597329514751, 18713076926802447445433, 1717621827062315652393029, 1775736024449353682109761, 1289046496355439975545911, 1081575117180716851652, 1165596620254248446385920, 1369385777763314471213264, 915349028779517389376853, 202580265522186678113, 122974891174462179098, 315471860425919172751253, 258904577961409804402406, 5503894616232787966, 1259524972426109757979982, 974406651641260639290715, 256730059306354766367782, 1089400105371710931980505, 300589102919176958431149, 1135561375945707099648570, 755084996456595104996319, 1296829076834775847707177, 61871086822084157053, 235387520921652045138124, 29121531262645243424, 250352874494726469451742, 245642703802837666174012, 103609220650669515495, 577273516853366778849769, 252727081744825272606980, 1510274046581798023313069, 1177900053459247360000278, 1160888264303202235174186, 1174627755971513297042856, 1493717087207471790246479, 37498330940748541622, 525561420611814237331361, 1195364634462023177019232, 9163952252713579673920, 1131741260692259424179226, 377843292622882482501338, 1209537322689231990721877, 1254343076663137352782585, 1457972375008824246055780, 1310946312335816134701291, 356192309184533916563688, 5095291203718036936547, 1146560841527942696793351, 472326166147228281559440, 454138078134816876599002, 843118928594883074416, 1210809351081891110061415, 526912103592318639651, 1038968910176798162338702, 364900073689781137743573, 6120347735958515144247, 5578043034879881893860, 1168758525474674028216793, 1176757075850689579655228, 308178552206810915459762, 297023586854003965435999, 44611558697658928774, 615398638783309032717, 289749696790067374823264, 1058311797900649518769825, 528326157668184994313743, 1363300081567120627868071, 6140037567384882652773, 475805629660537486089047, 696180020651138576508124, 479706323047495171127243, 1057829403670118589639144, 1127708552463820284063878, 461239294600533502532670, 448133837764156397114879, 453788593423891827851422, 9972926204881074806281, 2193732432546321200381, 11723616909086941439240, 379840549724487270762024, 466644154422058322303023, 442593131127427957509450, 9624901770085973629588, 1741775731180820125210002, 1099839468176310377898951, 323120524320378547290149, 1703470598982495853931129, 575907530390468903823484, 344722057049430705769508, 1553905479953596010951816, 957310034038469763923923, 1090239126955954839120265, 9550717279985948705039, 760793428344135988650305, 290710009337366847163665, 6718854418833983156944, 903747642798454173876472, 1765027419529320937593879, 1756101411224524270457294, 486740676074606754660030, 17971872598197645019125, 345347607391889826398061, 1717691092956253239519144, 1746685519362826820903252, 11183993204422120826123, 364983644592702845804277, 1403310567732792463875216, 675739706371595511869266, 1564067275871782096557627, 3594491488341412826792, 308694089166682717925532, 869243151479537270175882, 8147847679369110753924, 751579603774576363311548, 353259837130012704197293, 407921178917158077699901, 500056341915573475298099, 1311324708204880865074195, 1343779862673978297828038, 1422995746942710685062179, 47461317107227125720934, 1378634532515801107175174, 57077817321987570803872, 58875258060875118872130, 1475680114719909987008570, 56924570117319321738363, 1618048122726734231053200, 1580378609817007591408707, 1528949141858132025657187, 1577229387762082421515339, 1576105649745508274282528, 297680194915568962071982, 388637540787496098768742, 1683062591500697651446211, 530660841134317139731290, 544729311812963851448288, 600904763131896680190477, 1395262435505185886548827, 1334402681276981843195993, 60127870952400548229061, 1516001564176980032452756, 88339267074529072690231, 66827806180649610033380, 615209709971063738108019, 1459928308635146288645674, 1254896064569467376286876, 1552648039018749925262928, 1130762966145337517821592, 1173211031753975928973316, 527259091914782711972517, 1391273003597653979755500, 35965775881451710529398, 27609107834418264570775, 21085139573799507391593, 1141988620222100482520158, 90643325658401681861934, 1172002738367022949671398, 1197497593321217901436845, 190846633359120950349672, 121391849542393591457571, 113918666888165299677309, 1207376207432553878248902, 4686200170765609046146, 1221745496170876585032175, 8673813369803759519742, 1173740821628406316136964, 1183218390371791076604260, 1108755896812983772830983, 91885329129943694721392, 1097538349096005298375862, 85014654171913940963609, 1071102196387620415251016, 1065227088524008572970452, 64110946064103861269663, 61337719146709678232541, 35780206943765337938983, 135325374041240825561750, 39098836233710706803001, 1002318040393804286078726, 1083322047532348163372507, 1067197971901034219803523, 1032849509333507863515750, 1007908929342791006800116, 1213295035766635433724086, 594647800817349233026962, 1011364487451332223102791, 33570703442743588221584, 44784486540163876533519, 310772050482067876025192, 339377960381458897058819, 1310495468932772077264743, 10988393152474126970029, 749560513579181383428911, 1174418702744155378352243, 775029684083360018830637, 18664616608348609877091, 1179289180089875337264931, 8743207325803689152205, 680867260443657869796460, 354230453563947765167216, 7986980359956590693275, 332054350372591714635105, 1201808529290198112143835, 467221228058448774283388, 25844283113978191, 1033944298428237038845472, 1048898981765644123836751, 1074119662067400357249703, 1036574232850865584297816, 1055202351362399703222370, 67004382107130233271]

private def directSupportCoeff (j : Fin 843) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 843) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 843) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^25 ≤ (100000000:ℕ)^8 * (directSupportUpper j i)^17) ∧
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

private theorem supportThrough640 : ∀ j : Fin 64,directSupportValid (supportIndex 576 (by decide) j) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,directSupportValid (supportIndex 640 (by decide) j) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,directSupportValid (supportIndex 704 (by decide) j) := by
  decide +kernel

private theorem supportThrough832 : ∀ j : Fin 64,directSupportValid (supportIndex 768 (by decide) j) := by
  decide +kernel

private theorem supportThrough843 : ∀ j : Fin 11,directSupportValid (supportIndex 832 (by decide) j) := by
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
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h832 : j.val<832
  · let offset : Fin 64 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h843 : j.val<843
  · let offset : Fin 11 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough843 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267329469147395514153745565571245212015575755193602916657805197797766897546650851211008382613642801195131579120283495042649456927193320732879231937527834030186683441582224200099567967241669486385417999995555827580170017335297850631042652205646080 (-235200174988323027/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269409863603522896050559418211381578216683774383282821380125486832041809575030683753999410772880624227072907699619096295343446498819776825646782888609476988423553159728861220731926670760938554127893505700363348783169407015358188145375828678443264 (-29418741574716279/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269300414397870440517155158383697906920924704412628163330835946776646394114503632645549496967757171847824860596992619950550216305357662741078904052176128437869595866382602712272777632714921506909892360916997020609290266375908261010060711179485440 (-1882736451231608949/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269594692628584144270569507686012793629386748775686363215477535658592871606287042482675681072791752583962086159949987048375847970837168701042946243026793766076956133254172100946236380445204750683226684097413500065473519951354937203202841319997696 (-941452974832671153/250000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3266372452794688983867271243744307109946458651419154320854269634294409890356069867229299044170964383450222613078119194486688683104624049235603310973587670444583534238654654183503680828525552992506155427844226143640794166523763115926588719517040896 (-1881050301621883833/500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267649664074830652463827592688997936796046167264926504738887645077352315237069453625055264059202492413908648438507975299364456673211794983111083136288318141207187834961810226738906611941402896260799257651326189242699649458219675256758654487187584 (-5880580663350903/1562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269238110138013389316891589477468622122152443453324400953143642699608768927082226110005446061606078242661926362707324555531005055108257990765858387521273397206730385938237286268348507931087569300645562868919569659367498758979274346456469731000448 (-1882700584449951561/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269220424271607275353086718051167880594609325047869465361576322388449659571477671291255591113825339852739413236200746654152663847765914960938160519439980487310973516260692785853382473281961568681451260026029122264818030658163902920846679431028864 (-941345202773142621/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269866674686037573379999526792876194668521259876717948507381997997014468676088378825272303044430542395862579645987160478575239986853867663313945447347099519269186721965022326517504969145552918055330796943115014306657346071158762551253802762326144 (-1883062574220632739/500000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3260450578758076017205219628653299565081843659790691318834515932494754188896236856581539259462638493040908471395459089236866031404036820769331896448575799960587161772374947200460365515306829418302353640550267743476390145289579858307713970350710912 (-234705004123539027/62500000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 843 46 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269384181329183432047749317598178513107562658325163938610127485914466951388435861125910753205914360483224662677530223479474892606928188215411747158483894536270793825841433270904550138225805070247146654516092833954732600854381182975811743723192576 (-470696175248218683/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255022945244368365925832376918336806786112942237580644887234100190310870835478498358006086085795950964785208345222711654900299982957426727929793264578330289833361139976638947401232039116296281434158943717313780517292072773939471468944799888736512 (-374902872607077363/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269384181329183432047749317598178513107562658325163938610127485914466951388435861125910753205914360483224662677530223479474892606928188215411747158483894536270793825841433249998806600383461790167277971199457925812999324132329112993978677717225600 (-470696175773618451/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3254168918458332410853323768953744458273402419097136550488176217158878950171194786483866557472181793344812862117205435921165170689489387760626241860161207970823777560447757538040132843783678148891957111554782217015618683656219005076277694357258368 (-1874022455319560541/500000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 843 46 4 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 843 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3260722118017696518954928510865055390062565215293584135564405857900034581547622121266354505044927187674976797434658374232571121701597501908022591579510187472151617941266110506599518333276621639301493935934265578096837341127312942390841109636874505 (-1877796396832043883/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252215711168126269013915515183289815741304537519861386973661713075030490270550536775698287372531935540220157679103071841061580953557234057828637807436215765190220063293227408737480509591996729264408781081477549206303108248309212087516502534553865 (-1872897640779120099/500000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 843 46 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 843 46 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269629048531072543658014693339979430027612305488731883170737189053545683757862344978228021903984866647884069153025476017450354833756181148695827897157091605133215634963171393023258109916844731563276785347323978869353860648615377586701401990267145 (-15063406112194869/4000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243992538650365282810645914622020564262277682178213360986034265404765903643936409095916437295935512190478374826062876054271489037751732691411816060702617647085121746712478472374505300001337546344660926888251236812975196592739911252812083734724873 (-4670405193524287419/1250000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3257538870440074779572666402997941935727614892946253315047564145208307285090804943817821472623252024975813631638381736695423716331608775028455759213624991675256844364549754279476943892884794669085878558462321983547695991512344115072411787394199682 (-1875963161041170849/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250915161837469751264772024163098403667841984851425978445392984230203748445060200549348455116226999636650461432307894514984258885737158378604971609047673042267706393206602515799157283833567533086892409485378466554317384469598304846638172150792322 (-468037168872506259/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265276293734558804683523157537262607950645805611992510642716491419026350237929782442806555693379864849149099661410287280925019962057531118072143465277972208996777168034140133232587092205719127128502230954650025864891229976361821002010107779645706 (-1880419021911787779/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262450149586135480800440928983424250414334340470186957483193965962692392912335211387044502527327661646026353107204915236120372202685052259852627641894919102183778093302147981487866405590786716283994634046171353887468819329755776818912512765231370 (-939395758374404919/250000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3264831099583438560144617207304389223617604821501689692898070160827154682874561298659771570761438795385862871676217565409170748469579281146581246566922073995803039342447159278850024789393893532952948720947878660044686063629418762653868162921214082 (-940081314276062589/250000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3256643741596323000533656145900957863510912253469335210844827548846262040145272311964744077750710465729103143549397957616679846458036811587959988913546914936952153046135336841691607681197887008336030561416869489750722337169847607542813174827745551 (-1875447676638915207/500000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3269394600101735313426351346227778488909470840014857289775830588938203215292085417327123475546540411953690234499143232796039975630100320868322130984153033145961223750667341459286362722604542200012717138205030062259168493834382052688005377094746242 (-941395350602761827/250000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 843 46 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269611935697156516417492467567030848692432747742664759689554238237475317904604404733496970273158953396403564483050594270909856004647031652885332456917920807756497431652929239944358821659556303308277965585564298863611837067321379340051004098773263 (-29420561050220511/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237043634109500518311005078714410500356478629151268272187728341376765904441419518810260512257998978965358739280606697691352181269953150727434866585031475765286822216252513994430079589774997848753022244302439170545053307743710381146671788223742081 (-932080145606830593/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202818435122998959461983842521487386126231791346243918987501017226144943204428320566797049956220058181392373033346638262193433066598965506477754220991206391085382118959956413725015984820057537343530939291386639349055384503375305901856128638025999 (-461112656606497347/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236214872846901564466607420215139283450705552599984464133908409871025234842249919569870657807739169012539183630103135063455873132747949317684205691431072254633100689262732331099810370154926650694755690130839533564976515682977185727203387485470850 (-465920771024265963/125000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3239209644829068768610492891489356348427510843813950141836972629769542499559493453961423183637628347652735137537084748470401220716408778807595472532683813313698696621057821469957289546264950044882643702237897248292011684939190920867524692701774097 (-932703880169591571/250000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 843 46 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269185912087530734956446461604516219419775316325098930877217345561105788246085203401787140387096361231881216799844025977586894480192412783157344379262674935270981617892204934574863787285453850214030633502417151146373797409514645170607122122965257 (-1882670543661611283/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260551276194784970450013748821101956678184010582577354834299842931201915353734396909523664015851529167043045593341310150840595021039531377576104547632131774873902426590184391324479995173167722180589545088355655700701873967871195605695038045544577 (-187769797239826761/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263228952834351070504038793951891852006159365757552704162067484995749772519281449501473476726291816393054227959716725324621666155376317760848129628931050201917634824190514323081572297835418611386372875655671999710613179236573454153289167353577743 (-3670390601273667/976562500000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257172181740128977414885499658364245868315310110345755680859723855726966302723558873529698409626188263037472018917043904605151777785060909486404028052113078362777459487209396380939862460352555607694229036067494931575923698140361471750384016851215 (-29308625151081183/7812500000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3244285722909960971443552721710218851910476339700243239253175340490671421676600663073904180282744564519447255335468198891065397725383015293415321109689374363796512766380797533926522057600339259461594752985538915084134030282871646590528515233722498 (-1868330913638331969/500000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3252864904885802387734284819120163021728632280816959698892765344920307460573608406336917407245108496884827217696716951300171113127556163723940995866323637650757924879853936988457612382187907275291307735575372609381284605283749794661272508388245777 (-234158947424089939473/62500000000000000000:ℚ) true)

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 843 46 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269530747412050203577120612300205168238579273257674814732243317952166754167059092243165856569980584953211511631140223324753579696505678503592588221077110200312607554616971412757811676618497339699733933528079655055640087158414081078170893051396367 (-188286908867506863/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249277304745461717291363049418371266448653501626173967271768731845144790793444067862627398572036029634671154158979090327690209092782559551877011977206742903648150893944515148657719275088954985397001824326457316170956486773239122128475550470795393 (-11695034231936736819/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260367619281635890720927380895027171705999793527978420312270194826478594637916225556861812503228196683744638138246575720953387168297623332132586021515297372235004851208860758377061956418054559381286668731433849535242968749442657447286023615578383 (-4693980453711773577/1250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042015568409846068315851096463933517809112548821942903813000824728329380412740376268159519068959970861580022659353200637906610400824883099200138064155105720562330688307517156769469863108800476088508369649100780966291720322465095590839194767765634 (-2345486776992096747/625000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3057052748410862778244655157680611546972367436190458410894521706926922799165774303760620715414671552195785145589855721118207164755259659112079425208016325690783444744364188862567831484887820581759243639436715233906438647948944108686477713767039249 (-1876026282148267353/500000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 843 46 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3131342269319488808930989597066412956283541838595120472768044281121137970186287482715375387167992041140791941665995298973030836285134465920973015988958217893762328859343863562534585489696429163462400593916207569043978047977324455088549129168519441 (-93712468513723367517/25000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2924979985618232841468878705742712348433047491822207934645255380456685169468689489065337276792911102006981356997898159301142183958364250853170710073219215574421508668020334148214932122718587170203931833777268132928313718452820496906290321648681231 (-1873648807046164209/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339302882220301154876201815237142491642079284422185791649942797300084590645467160022555210068836154309855638565341526592931653632075037179555703295256083229491015908222961372338019948885405740600033023847230591213464334027448312554977854873567362 (-372262090154520231/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1656828635664871115184098607567914191141817536209953790756767058044615194078230452369670327982082078058585970542588278391314832241711362022013808001997492376693274717947897724385496187992317689831547844465305095819797822499100894382863261572771970 (-913830266582400429/250000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree29 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 843 46 4 :=
  .split 1 false packedTree24 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269753136112159050915389045286864815738951189008120352623065816260355445232008398773392789208844348909013746727765706072396629514431948366779059115765340480589730917247743835921467232990358066421566011695097666029815602139470430270798406375481472 (-1882997144058248727/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245864792077847312677060600695562733961809694451109308360568469466888074632858029572913157695266098949887252339667443748227233974508965154295380674081647787128009825575864720636580736736432815027452831430022292606326061722273748691767808395153536 (-1869240261735615597/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3258596401900970369030320635401979943058372657435558226869497258999726649922552847528245386384110161820623006575163263883060512804502065631022439364620502830294345313507909420174935727832259526896122353145930127086881055674672072115718001534107777 (-58642880642776401/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208485570170731314651215821598030796547059299292632120191711788337706269818995422201020886796582419347248381172477064881791867843098180582041425154141150336077015761438047842200665973669306570862941779212803995368104100238756980298094206488383764 (-369542838904145751/100000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3213671748630560657952639457483045750432327833586394142953199745171728255543551505795445280764447815887124643973675559417827596687353078502635000940351942492554552847064461002603071419330234374202903493812764064166255302783089249099237970142986516 (-1850700883967209767/500000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3237747474289208402216543450701076089965443503210391418966907275130078701776351135240931440226676189155805326739020499895532409277176769513577379360988683277111957061652237229985024140864529223389339896823703507933460809815689467752810989773291799 (-1864565638997314413/500000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3251988399597986739195025521481754434600541206538311942106543362607534358397672555929308791869294221631680642501940947916416647735427817585058854281964972961706586024057596511542369636230437974295472256821050929783495348989801818010884988993437973 (-23409584201729747781/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3022935513954924637248373105108087039737236760652262056603115119029063984763083149701913984026739213445827458034423698955506737017871767772076249327335844234654421971445556092017018825797358503166355237024037486939721306991553256264973894641680661 (-1871985265568535267/500000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3260651921537630951501352636204059563412815744995362273138194358157592370341529660456780048845574225048039779172961567739517141650398858112060297810069901850160160744148462450373800745691625855074336019525015047904815630160760008129227216818745629 (-1877755961574838569/500000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3249061688247511083421391448590830414747093497099405731520339992039459131589748449229783001699899461402076804500371785822675434707063321463990060816165175681354121848838960168317320351526546213625569326196197433134843564145530915683591976238678145 (-467770325056932285297/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2302915761882458515392990196049683466775767476069222258109514923290868740373889401412127966113232575630657378157452893116462256848590839375775894499100927114640209326796433320112623817798757941786396265100066880037666565965884461494425748051357985 (-375393013171276490559/100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3168692474945049473835655625743579415695330606233745358044704041112879255272018851645617912731211394458095641565688487717756111009574135572644664724624788404875833938985171658469167998271249047989297388901151417220743120689393379449310096826753153 (-187392991096348285443/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425510228674994191875088905026216825744002251618773272190490804196777927588248674516145160905594893975965203001545175087860925051681712426771281827431371257803277177952266817010614484533091526020717710329381445401002499571527204304886187465404706 (-1880851960914619160493/500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 2379788513257472895100855022158858709304576676991060037774340455082746116986536721148573529490495124903272272067849212328392366885893662984095894677941614234831281511610090088712541738699806561470035651249684439597458172131279232102046328980144407 (-1866729826647833421/500000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3038518272980594263359858254895908649664630786203132187475804712993510064111732285060700224171115242761683125784847449723967492807816959264438266939753712951682627606482128835588801815002129455428917648153646719687981025829757024252085676319605021 (-74431465017214983/20000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584131795119860437437520939754126058556628500776831332953561970383402637824972346782549854342512396794175211909278617947942901635903940146433343166215354417513779850424961280018709749536024650713325080365961999055849436330038636124875180032118913 (-1882941139093644279/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2428064286578238452052234280581492576149059347175949307429619093954491991108829756950928826572695314331472447360032576758268953985908379535971530033997459921203702861661915775509949580439454959917331340964691414102093690661404214110840440125030679 (-468128729431898972889/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2165745849041451140482619401620182520144155080856497097826596736591173577931661255664625185686170927674034516287557970723325086881134347394887861349555077217448319555466431788586367162558672609488607472422782902082782195147766861202597274221183255 (-919837279084586541/250000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 843 46 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree42 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree41 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269003791943332867782376096641985054260522103412330409849883741106808141135711008879074816610417521499475971790606540643466663494307114599955493134951186736444277985858517681741932220733293189891171358937743235990280960876382228479698838562439442 (-1882565654714478399/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258359505060083354638643321513782798729124644637584599907414199623505355856470098722033503801932461316791534727584173017497463811899795894232171589713635066010427790047273686931671677681876092040809432768036931615238418415100886081819826831917349 (-93821789915112251847/25000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 843 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3252552862647888948950299446775285237487882223512350702053835937093013647205038610028832998778477766598719388205166674332420414551375649706031715642684515105200431643937621090179795950927106068460700430958764267853381311402259288121208336839246118 (-1873091797795927701/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2125685564393689687516823651416383071978923373947528705502164866071186507693551011141458679273460875398187391363014437932748086475742135488432769328215263510710032534735063536928351826072387557195904319292519951444898889161462961049030286729203987 (-117520639674435599247/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2698432997102296735875282973920393909062183164171972352067074214375950665287646031596853057952028203575497641199797910397779952174714470198604486836427818605464287743354841644058773722823595276391621622671935931547235385614982416451904603722514726 (-1876726640283618911181/500000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130322948706925226184397145903464920683908472289846442134022060816439927872507664350250848458581611887297930375986301825948829590819531718554149058677751695957520526193923832560487311910945305172029609124685733729785139198901855407105219145662761 (-1879658377060466601/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2959952965957677662315854085867928775655458121608562200015147846165912590206715090680470893120196561529127160163233297977105742015814770265447169639631392662242159854972865869648487004628145567393749244038182034100836958077491196174466715257028739 (-14885328426139941957/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792991209481748859111975155083710154706562840965649445703115331024267909197450672991802626975834525586450095571764533177331626660594033771327600248945494026347629846646694293877023335964575513817944737091996067387645041143745396396251554139504935 (-14924054089620666933/4000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2898438996045409653471138218370862633843458900605885953882123579741264304054181488957551386625150394060883055030083014695485165615137470648418703893459638577877062647750929148241046219910917623656970347964955430079151206561760829095835457759904032 (-941256378456457431/250000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3223611413926160041670371620391179771764442812657495171843548438216659228862350812702849446574349587434637634092510327756426262754847657845539248228015015001022811491113061421490497746745482358050294623475513846774374824871106398171069508903584044 (-23272574196807039759/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2210820636824326487278676937388401237241794847555077102656396884802552756102390579742904558401098897357932013361842095159753173434461572042021373635238566665186432213921451206084959379900912592454260385943801482937946974426472690074940912135209260 (-469100530254470202219/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2830463147115191281702876964798900135560230531892536217830180065689030673829286656666312545181265440777591977611625806231868838674531041009772031519972955285345803385555801982541186089185083331091036575245031313080714704756660019988838292932952364 (-938680967889569612403/250000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2092001177843398964721561738467015898518822324799020436397622677907699507563351183339162405589049032845592868216126734949400449079033780919043014922673660258065314712035980549735794193625207009267588506505779638092839188652035114250988071556178049 (-1876584705935198556909/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1390824609431897491485572204123649554219527086091081656155674439240720064185691143719485667434516270170448237514032122828684692425080639238727166267790076733537045305836993800711678897227430310915368204006661050835845177207865964176197420879335720 (-1872340837913334351123/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2219204440767898486170233699574618842237278839223432076954979819213996843267800447134504351678579132243231207797914345518009367034441124401079609187532669460976274530881994499012353983250000742454964829257146896585922920867361769442555770173579395 (-234363256260566406279/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1541513843394775263888422209229262908935853992408762521726000553966937390513801295002774939823015600775825876777515881252597080879975195923827134151804200154918085468370902477173602025309050688635237657025516023153050679428542750931028144845627688 (-466861291888953003411/125000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 843 46 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2748088450331246688805560763223326265007800883382104217775434722051878715391834986500146455473656271285302477809544866723117582625826298722079092435981364853890087611468610527839057485163566861578716689802726184859887534812799697771338006270189696 (-468366309035742423201/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2446943310816780358184852406544666047414649457219998328482920032219012151345851337506869110397878073324271702918382488184214642576919858369537286282277305078523549742322422806333922415067942183424783880827691233646437690383261203763378147366437156 (-234817913525125091721/62500000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree54 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 3194849402514697943332678915978133802230207370481710506227253902292498227662000530702264663968187778956569396700879643046811709648645557113339519889591241291560402068124682267196063409898034155526214423952933794406343946750051665764636925940891933 (-58740207083259543/15625000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256921297697092279191329418950083216637987074287211475513932059555779027616697326622292297071843890227775591979358885879338802854092284446209059885629072841024896484573501199856233698522317783688853404069614869007824675417064257928745325187412097 (-234450939990998838693/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1273202658121093448971891070471046889382401570800077023603673358433583949811865942680472846080357693823815781486340200792846702838120608215472119642985140851275998821423603202078985485255214261300756330670321804677875310272210336829141958276129058 (-940974169771646429397/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2825754278672871945629758241999594063343914568353176560422958159553500251825545538369517117500819263070518216363142411496442380417561008408688946577190434003000552908448470800468626106324824021055288290724335572584636491281310066882468496784728193 (-938644798180484302563/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1901066413456796739510433529400999998552222614251493040573803096441326441895727102308780061766176884994273092157617636027183342811627644970321027125904539191601104637557028273553087875560812395220430503112780719825847713205682317420688206327251234 (-94141897957155346431/25000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 843 46 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2709174673461969663177184130884351903099496352097461354804087633948521016612548095873861521238006600761098642014685917621230676979126799050789171787150674606216337045954744310297354772633133780674781244325687153520070292865473731469612414802633005 (-1880343629397912910359/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730722607873584763110466097879679720651560858034355675274528664756176592426189221914462579452867690931785518015760789940459841344519893968794338880990887394182569303574388650199347449755202351384131570399444615921674913098413646257874532038869293 (-1881939942835527244773/500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 843 46 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2751603353486109720289176044294656714304036596658941197405469757795570826021803132254457275101186187890754112456808645235846772737094845162249032867936137817831000947901230313591517238020792180213054662625125860731836393478135875216879818455081247 (-1871523886464307382037/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078649688449781557632569927986898729640637799583306671749761184465601024587377006969539814784744819290149493584199780485997395700796188330198607293291671203764170203505991990819672293749294115475792990715475562488589180695231899025871813016953118 (-1874182645515723916449/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1147308357686086159565519190841463421855083804374298406995205628146450463970709537814868495284454581034849033924468573306543615607870234865365332367987759973834932792674032083741936603104308374707602256926480841883725534988085574741408715139871006 (-188286773097146779689/50000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 843 46 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2735711391338047180340519981714021452899027703194525765703744963138302003892434071361448538267344550418914330061425972228814469103348449801354489901547415726982100193380112742650800662981368148430731475638706577652511593934040353807067485887271213 (-935831004487885884591/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2243780684259914270565024062459627547097546935097569915109461281748249400644650319997462557938351890096940760833294705024430782344438072209909672976363832996510170522346370049258812441193230877596990470843586427675657086297784743053265449785393453 (-1867248029610381848109/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2429791562785667907131975381890515921189711743386020712625242207557053964738881179147526170575292133841959316457043670190116531586357595201331742738893571360664185609902575589284669600503052422207792282406741972657682020896288560414881354463740205 (-186425024648977821/50000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 843 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2181935162958130759122855671168003072544087099706050165437605891960125698527318658994603136617063860035732612287571637596458537845731533879315967364902574834587102232692837707880296209595314684036484391884244161115646959491523322225551189209121055 (-1873791980749604455311/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1490468786376785139968167482409930201051310685879574189886163352956475898597028341890570320065847401475496911466541063086703234897060307546354512563253073879339560955321376328864018941945357463685099912889259859271545517232594061676013156162429214 (-186730485198317022141/50000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 843 46 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1383073329169919875417503709186325710356936204413124222570264618296581661444906320348968777657355570709405223328219048546140117451178944173924534830267275294228239786953148340341947881027545702159444360126706875880164059934867777484961453377130780 (-1876083598438203040881/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 907680678372692785652376854334817046196843345657434908606556607008611748891590030544344827694374530673347415872028985679224082376691528845375846256220696645672133953495193244026616806820019672738372043353226315423665167164638126441709216285974812 (-1869467042007655403649/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 562778152770609908099645770124627197895237832376211523677167033349187548036998233981288379560349369049521274048070710230551432954512406035095214067588125537433520689020850238687183974632960273786547911376183991735349803685490289712410401717362972 (-1875450330911958099351/500000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree65 packedTree74

private theorem packedTree75OK : packedTree75.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree62 packedTree75

private theorem packedTree76OK : packedTree76.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 843 46 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3112202489250917184456785662297250359261426927222596720938543497623426588224284508815945999907309076450720993974881083340119084862686151709517583747484924170520233142371594992189399265379459678711094067202284299421846621024980580946622582463250561 (-935495360994508713/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086029542818471948806935970834868879969573221840315517418495295037423243032028451241067593324367072846161022182873651294929563188581225447427123692706728905473998936950725525725076428240459559613937931438064999317394654549687893745362440371994917 (-937266240393937281/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1417349918752030838215778296252044424096274271432629888119854633934800844250785453573628030005334152176748810717144236197339561920304776465734976796182820303559627819124155786878495774878013817467190615028206590891928787832832040600846305964544275 (-469933564630948951551/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1619091138216644716588278554299785171116060458357940443839903171363355550230870729192728116594902079911063095938603851007612400600150584296922944834806256633627618637969148986436823560125044297462107223549347943476237028091892179426395363513106726 (-18732846140670645087/5000000000000000000:ℚ) true))))

private theorem packedTree77OK : packedTree77.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 2014189564826848616795334581855347321563183483635771155603432354395244189663536672432568191646387044636166242921908937005232236884175673593464949281264454990016686254828156741637119202548129783410321690509551446698796858610179918939386968146870548 (-37655432463701056539/10000000000000000000:ℚ) true)

private theorem packedTree78OK : packedTree78.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 843 46 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2974153961320652929097559535487575690642445060757944860183128663339638911230170583790159605209140692276869620404701997768320108025001797559108352039801500284940808070719420642453725973268395751995507243491060167946521621115157646990070755465527597 (-1452783590652669/390625000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2728600032086174988184637815428566799458586502506211740431814033885112430104859386784255983127538693629589648836374533043340294331041299338377710985626605322854336819393947623842583698286001469458764349911758002257124368721805232264588379932631326 (-117230281584285065757/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527812078216149462529489908516800225258918142719337512589344988755990420138853710467922340865605096376026230989478375428598231251909619252202319638944646810228816498924658653905904072476732113903783943318709671760250431531456279062965113016520834 (-186556608765611619/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2385707339803114700192321148159293702770185982710885484490786443647320138703685694475947064288143212369856122737588846586006095025929022787573786776093489911473531681360356920629998608451516794836683010443546896391288266527109959488577776589373724 (-374772102970470501/100000000000000000:ℚ) true))

private theorem packedTree80OK : packedTree80.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 2027887385569454693280405187438979063117057641415190714694218895805259689586205329455133211777299930138700401894592984320716011007122761116531660820973120992943398314406481567401042330988829510582988756114472202273524906965949029700789667490595095 (-940083717235105221/250000000000000000:ℚ) true)

private theorem packedTree81OK : packedTree81.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree80 packedTree81

private theorem packedTree82OK : packedTree82.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree79 packedTree82

private theorem packedTree83OK : packedTree83.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree76 packedTree83

private theorem packedTree84OK : packedTree84.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 843 46 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2635745665025292677357371633487637935221316316444852402972042226479970762101416233915379979226881791620199177386868159009563799659538119910733434713363042193001725601786670785666457823174292435060163276619899226727148324335022128236771789192323202 (-23506111527517598757/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2690952344457340972229555112748237515395075776654945675877968469058348680622257982723558208122620428610325742632068958832631044315534546212529621924936939269077137600897068426005034086248305311086889079588327940887580026379303629786140703267860761 (-46814035412437857831/12500000000000000000:ℚ) true))

private theorem packedTree85OK : packedTree85.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2469485940141425591693059419289868167837892034265019167551228679803778983662894744687221640110444689772066233780875163522492196000054661969398119444354166941973355569766312616225315230419441594014246515370151153928463933527832576738344681964150914 (-188070788186635053/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2411277976994365274831139109410078387884825684415671776407811510901439336382700636829028645248255769881906384325396519557154796748797664196474846778705051565723451846515922683486683507134984241760074360414078851352997066670902601441303563109228825 (-94125931913293771227/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2395437301254186697693732849396832079384507571304387517728577476627015573181949468962235521946915385676949259328199668768275729693548725852105631731970409781676487659492802705228146004705347579016592521963003111676857690773006179837842641827823892 (-1877148370368458163/500000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 843 46 4 :=
  .split 2 false packedTree85 packedTree86

private theorem packedTree87OK : packedTree87.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 843 46 4 :=
  .leaf (decodeClippedLeaf 16 2130714653810375548134876368389915374880951667140166235989258940972377908393593916393376046591177023515888826644400572028247377384546598701222638185999303467664505983766754167168669763345947580281156758307428318769671948497907389641912696037748866 (-1869196829266190739/500000000000000000:ℚ) true)

private theorem packedTree88OK : packedTree88.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 843 46 4 :=
  .split 1 true packedTree87 packedTree88

private theorem packedTree89OK : packedTree89.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 843 46 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1912368307216557395697071572699413681695162670916878657310608777774880440375842145113407593840945799792969806444404926293424849424174295582903151632952416529086323403327673014802736825962764581506502337548491991944649492528529273428057051482718487 (-470668616324090973/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703995669257650620426939543226582254791807602825614081664523153179122050298749890454952642160874462627138061475816766172738537220630994071463133512370654109440473746082187502180044922098223936814907780832613593588744152120626175903070554681147671 (-909301353979895391/250000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 843 46 4 :=
  .split 0 true packedTree89 packedTree90

private theorem packedTree91OK : packedTree91.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 843 46 4 :=
  .split 2 true packedTree84 packedTree91

private theorem packedTree92OK : packedTree92.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 843 46 4 :=
  .split 1 false packedTree51 packedTree92

private theorem packedTree93OK : packedTree93.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 843 46 4 :=
  .split 0 false packedTree36 packedTree93

private theorem packedTree94OK : packedTree94.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree93OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree94 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree94OK

private theorem numeric310Positive0TailsG0S0Grouped4Support16Direct (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (31/10:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^25 * (100000000:ℕ)^17 ≤
            (directSupportUpper j i)^17 * (100000000:ℕ)^25 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^17) (h.1 i).2
        convert H using 1
        rw [show (25:ℕ)=8+17 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (25/8:ℝ)) (m := 25) (n := 17) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG0S0Grouped4Support16Direct (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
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
  apply numeric310Positive0TailsG0S0Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG0S0Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
