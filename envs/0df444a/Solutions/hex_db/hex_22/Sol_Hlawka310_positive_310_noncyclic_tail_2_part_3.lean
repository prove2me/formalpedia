-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_2_part_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T17:00:50.313418+00:00
-- url     : https://prove2.me/submissions/63431ac7-9ca1-490b-bbc7-6d1bd2537ca6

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

private def supportWords : Array ℕ := #[862994432405888340694155882438509994587847139287924191702522291032943462487942594756278147831000655532377124043479031572887393006051319663964654146232986855753028563196100059055838692958222975638997049721304589175460031982149648053084149992338056931463471353075719043212765619685220244714928802778178934892797542891290144664043277751799170755761730640903407314467099797891787591878323966739470424241470274363743240,
  865071342341415003714615335386425299504044746828574901860854546117187718694167495170271810619013909073416596130977873366053476183936952796400363833707088269145882111069115332438668077103468001917936872419695090521815488633764661837570963156838126005407922145350135692496828855770098340561391087550076737119907062063355897899379595726927915855431490986436150701476034849350552137491485333403908567862970559399139075,
  878023639169538721250443134901909626885181622563337783075012199266279923300045185366802905803948590037594336675744972833466769822692371888392173333281237767815732019070853239391223150686898105493151153940346099429740356519846331936077888600554288002092719210322469104164140180888228475853066836648620153566613047578759118884968704342741993029296743026268724238501214451127322588382134503970124993646578938291876758,
  972744106391427245255815950705637971594430697705435537086533161620186506460249999725600505932215545710720870617548554842415549623085520118784671605425319036280600287334074195616461854813414688617803361983675316479915874533798519545275976780210943209856051107243258138805019880346884913471397065253858465957304952135856587403991837136326771517320682196528285367899569526089126986584265825616414595431092695468171763,
  874802110131499122130275391848046698776987317116083852606826627739897870931213423181187636770250912014874348488719520618656123153793214412345920645212963101053640383886332349811461225516739161274628855816943675268411472989869349834995489353673143343198533760100673538075448681074196896927792683723524728421085836140625150672542881025936255765117651991068642135947783253113216601992557836931200177607368899686411765,
  1040477793397134013326937604711528453261750583925268166292692568047198058174618586440930896723548655558650159768366222237266414112520133102289416462349234685145660587032152014457825472400528796266248695863992111004941012463118155679189930850315307237773104720590507418531230290579021063402959913088766305650205570721362902071785054626483455447693101568485561961269605326740511107598110591085305092496943304192080452,
  965636293687338266922242541824139525255825793718663654854072233547882670123344177557887753005671547592924289599645203840886863966210865716660134713539231359789932441199540997402778979209008096276162210077887353702271377821226925580277208387034751806603640850800436328069459747757434557585666404777663021098384131494518981210648331484109282953296906422524775237319181817427161305832067471507528986608260048340096095,
  906628463801515892200702326986985696516048223944392346073978240032627472269987269878055668977536093336608769857264714914143618333902303609480535853536324143917006570913194229142481476934639079918404721674571071503193849246551007745502497883890134557923916286720056066893997072433928565290301247855121955164762995152091301494858528355585628815289840304910742817796518599301395487320673375996307932263483700288797161,
  810500166764793646271733610675907472232587723824438759077923059320148501011118766248837131251599638372762627882061683821373495542083471736319753641210687156134233820638208048127998364330696600401896872691374315197107602283915791404412535031913140041873616798913964374929453392735029703991211771964762541974658710828906757344764529817288249485103709608148649582454654952860872455285691475431919442649840368888920416,
  1038595553050394024668309138127039302758172233890036652388492477371888513202637011227898683973908173397493206575287109753208435091062451880558624315496155761634643176917643620047776603909416912022440146152053772977249151652182751622722737908670584103962820478317004451956092990327941518202811979225108398258284758409534064761011524752356738661354247507508946516368537900858739234034013378870451304249588863452773613,
  1073796392454413726118448917644083887459633709263805955988659953514452244528223027182473736896748276651035092712026121038464260078944248389536136974828810539693244568452287704980733118709202882082929613999933605133714095455970673616579719771563361131575401739267646138209689890600019153391653701899925431779743600834216100226701773080556479785865685320782543368716311705684863141516231633122336696260631430565936282,
  1088385761309075587561970375759165223549235245481788000589785246810117397740664052653192518568273505914786601868008803849982916627953701932052852626878886918985159735797365267268113616746463927072725485079526866858993378644365121181676477060834852291464906933871279590310142589681713649729377894255677350194660600090319307199882143824679846981742667340128627872440898336996546385453431440773128672559128126389989227,
  1032790403056595221774106035838197720097808315165865503056190196280248755036680233649491697258427040610655018484862105487819434783944998236981101695428812123288643430678027579915188377621033288901034830936768605066554418274192866131059216487378086487993443114741366564902435588897924979134262339562227450537764503180038418679612816225700436830018053907620223907392379200493266463258263410788616819247756327668788004,
  541813229551602718691996201139639945256705976332866232339020673095743461330948888196117533732526771801431523278017911751093060270275671088730094832875533887221280582965846990092627719139281486337825066036750388450831817613048483605621131184328574208267290364470816180008268763251451123913806742084003553831566615208316891765744784564290248351343869541578412084843329764825014465550816015437075569759360820934072361,
  532129608804395869771822798801736445146092319062973110568663569333973989256194181020034158264780813515433579412241469827696418735636937592322740474423396475846757699458345845131097088606803634122117185226556488402709903195332604502565250960015276905009422200330192460788558997810357769821775373041013933301333703730833889642009099508932387395401099882519057120282822713838016895211124421562187977918876286526089542,
  949629369134410555913564417429469605669932774550211426320086954001320483774384075388938121828175742697736736859277131565936326535342691909654595754270344262085781995734377761377809608612408700454284540596664148612738467222946725603138613491827500644276709182511172412999487655298581424981830565362806850295228551990561416141030644833019358788405386895878959170574005293520977033105813067457294486635828317147968706,
  1018898793182200561133016891999826748368944933918910658782100862224575674725236858130723624443973928915184857547728545775730823645857104363755400649307258986708457404248596954712046367505235414377643220569480169735479410785959717549673004014919652545319373895616289087228704377152669170528292208251980173672485616341328062063399497431229189744449229866552316767533762992159680150212291284550209513674265514248203883,
  958423846666392807844024591480098709509112279661121545317487659871184261520860964667656891190813914908761057238225059277907491780522663258422484441817929286151990650358159791642643626198824019175895499732582424880630005439698478083444300748450444480700484534344098413500565110143707888371245273031070888432009278156166774366856157102628104279658000554391506374712318040923339273221688714365435989349007807679394380,
  880664399491231664388538290015766990521614793935087958341101165860626367604230551250382427035355414809069017828290374436021019970844768990562447150766183489926397021132048173774057644675282446210488840517289292504338720243050441771784182561947467643722136017778379709916179604761296393493295659686451646267053869021671145542300907008180768895582763670225632004142656492696285388090633204283282847080858366314410799,
  605346023486117347293665740366451528482835377942331101847558629562570004234364294569756986167273486526502730116025612530054684914558679541259182573209929644282399626130047744086005208303657305267515583133246354138431622475044940208018149162888907213715768677924364985830496107490255666878126355637730050784710700880914730047499062885132975892324039891507604610650794989334369868241889200009392732863909513991091571,
  613789059610062151677590010458325509771679441369577168682249738774058989805971606030193615640693560077248310388261799569515214026536651824381666421346043196450627954706581297713359567684739144564460148197244589100306494807854139345770744576123978929258306647779585696664559309590912355131111052931314355429209747147787707993600389045583997564176392645383172309996423447749556603977135301411679559921892840292251634,
  662534974405207064051096567241759860441335054759372609806081396581619636050706870886704810889103770801668835691921313199419997115640906342394604776322453431978734574440253322825232826898194578197269931528878473955063651638439388911366171564599361057376017401384500358790503568285397702479810029065814524616418521740533915360051770143868365115828490329028059565865164622182343166926029534771362504777370776369781219,
  1065286265576009657890243395157149254845711047982287890425117000441419642331112479762821843058546882600630369080796625166895134817347449835775072588332921748213113128554721300960384846966671273990209595286155272321125136390750326624954031829353540270940673715300409310065441977496713606956645117712260364139200463098150516713329199047741589418566093151980434273284068956395341782004203426122253973365323763862618148,
  714184970627241490349057266975621550339787400351499099462654777762549147865616496038658149919245292899137801233984259390936181265940844246210861004410434713081233435805237062591274058857428356480813227379619549956051091531433150438546137789291818808732518849996447139180524633395556246106205505406315318386974183074672408124964570458069815770442673173208949616519420361393215241402870810259519974231036159541585082,
  806758913020530720455140410293360615940227190203931849028061057311806233953811640194542558422090867604200857400662560761545060144336607806335807094344605573346060586662491259871867723462960822137737006073587555714083753784394452938621189494767051095413772141846776380766522952866643622496668711532195042316356205979341479248740283289163147252762395735229467816813363535767153595411869050721685744786630162101087746,
  802128785645860280790966968562238738258046418633554752405598754008703479053086747769892858593563850933507636191209935420062806108507402488938552010848777089035414223659810166474571740091216071898531220119232478201685732247459316242262929323654741008522189848644574394685543222718262432660191089651362220011372689157925195535833776802080274690480076255730109880859247027488464240972465840383354937937521495579287591,
  990825809172989608686603824127808198709276738272740416397892816696907032212423486552292327747475534139829829884408537656762980722578350935450231559561126029110079137759295446489236347046034282021123610916527320340960668285547019341472922128864612327890430592166491162840493874443566603526126213957584464149884021923399810288433172207953067967463020112028195492247592870917557246199125026686661485718387253782439826,
  1020363704695162682375450282835877480324724170676822467870699688750602049578387258509825057338009309844911935883172475715038272704236273380754169249929141576301640572065943862068182234544677406923177012067088281300071550216559156726786429015584515713147565783265185679204529202392205055036283702215736499945384844203419357176308294410297846506984982709884112767752901956602847059732590332314569641570881285189403722,
  1042914971827686929797484000505691974154144013261024839368801252393496095640982029666967461035270874771681266511538937911967329642685059018415498288214772893812942205753615702744975593891938859756669282117318319216316291810272165990059129643631820047518345092892802390563289908706410326949377914884881123718982384668816361967277065466322332751510586065672878609955738638310806169160862970864561813800580003376322829,
  662642177303146703308312118231854296240513411430830211550884673994039861798322667165176902670997278372548362367723096116279247266526821834995607987434531980412631111518169132385345327961366081318039333113213626511690875997788590219792429598881613943862601218450896884624118432022933914984941988493435835999825412931025768278453691385819112616808716283243997040431793939682821006201580653904336641203691271059521081,
  1044011511415954060463517471918790255942629506320575498986629910565832819671009935038319849455115205022158922346255833572126040173675613771591290484067165936860332706610100574324767569640835845026261932090111754992105654267656536187163013742405156610523603444583100072827208956125548713012503771561593756040137233755735455696164575889182271169359983141061751569838777338508620236098222722186129340324884036609264066,
  607636632213726339311709965686783447931117157048062533539076674991935133722637284237788217992962907419266911697684475227343345117515873344423713038274482044645147035159957956885815845579397831774778091336813239499428164500050793333013678623127571663420922315844341517545170833226908635554199283305039113157690943280445497438594834344437872152822924718314233408620463883157500223155266459891857563621045416980472474,
  3651477356673691839269049371172626592700867474151928]

private def model : ClippedChartReplay 128 514 47 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1259572889331/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(723745149743/1250000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 514 47 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399766185712175835362454506503534820455428048187442040144386764121515661777801882957929346393058535280658860586501217493838349066318973999092964945128518217728048573275952087755946775557896917639912273132038361873692398505452171177503773237530880 (-1541626488139201158233553/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400464686270951659065609969971574990296892809256381637496680596880091967520456223758276928356912028619783696858971455342841945924860896241062530884921010648626710674692502816508544195802822385523714893514304410045641942356321229386951261285863683 (-308388645489340816014219/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400291474177284753932596599340359003852010385656814555762339842553180451239456419136646908114530096214625241566289803281375636513494391252331074462690327354734411703424073309924925147396931265947071746987139501161246275060508346112596198971494658 (-30837293417738228200107/7874000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385196652317127621438871094855557244780785666298661384888437861080571688747315772313751896900269031623800998336436904121020863348178073704179493818847293676372647736815887717193899316983066412235088965557131342370490485051440532246275513731453058 (-1535019920028935067539847/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400166188437354463030001117153258889588314952034865122380761147737978331291479467735860473471220602296349359558176160492784214545679859364662326000448327978504136322487511881910181787898838400266345314066704443760521696462609469842677849618206982 (-1541807883106504517384097/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400437883978563182768808379028996874601725928904194740130344992932595649054004973807562156868202124170187231895924436782073080853967122841911300712472072547632810181198790571907382149979660196867367049910341863878309575371100775412379096911008004 (-1541931055715517070958907/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399371652842586621774251719245890192411026427705222255160690430162663600471617852582729917950351789686875914713187976074312780899338580755572429249303586513624303195869296011865956300497732506071931124687538258893011985181253893311705790286483714 (-1541447572701713024140719/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384578298166203727617123260519966283343036296222278786701125559902296943749454556621643588313749829683035704615436459940447074546419906829130820182610202922172266883710171752864046058951725521340263196149884346246670001141452038843203010472288386 (-767369758560265591254369/196850000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3391432365829920020086365774580784293383285846630654412896938491461887720811042321179204490544122603299192698573091149323173757394142390956108951400900931466030722096161729716866435427329933327208818264535547516087351038473011214194237880715006216 (-96115468027062518227299/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391432365829920020086365774580784293383285846630654412896938491461887720811042321179204490544122603299192698573091149323173757394142390956108951400900931466030722096161729883174770942654219167309720319307138694467673646424299430418266160708014344 (-1537847488281590242217331/393700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3387013608109293281502706329237604734449015943341583364959987397113107534590131144333049723721536099153117296336478978783776752134423733197689623544266866597428921688762756750146729598424256753661079196479042057292523242859441353339248781804867712 (-1535843853550862920053699/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387013608109293281502706329237604734449015943341583364959987397113107534590131144333049723721536099153117296336478978783776752134423733197689623544266866597428921688762756913211394295460314359341483329333825667198256889240382147511895393409077376 (-1535843855753134682745459/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3382537911796674037321187670341727369413823151226201023363621585483720058668126028500970344948162805644338101626280494296378187956531635887829660013120897586059653910043339251343820805398979983107738010221551546055747915500960341071239082604380288 (-153381429080260235516883/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382537911796674037321187670341727369413823151226201023363621585483720058668126028500970344948162805644338101626280494296378187956531635887829660013120897586059653910043339416032465069837523529843649013911041891140286447362361353918113674071261312 (-153381430181396116862763/39370000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400304679971494191304514149218697088695023528499970135508396267377347769503460351315508464259863565760374577760804142252679543431269141449326663606113524793331000181078524508558681224993217065000851088735959667534199643525919030774756793561702530 (-770935325686316206052961/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395655302720443085283480283720319555127338596023151318432262324004569282449648053734978766251993270869311364143095106408903457730236255488503821863086988166630570818473042801556827424828669015479301146604783921893003962420730785879825302803378304 (-38494060378337155168059/9842500000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3388161548469004111172715867623033168195117008300579732340098580530878909282150051179077281533060956648211066686285244653616098717065022693297275404497003452851291018407637171944880136387964169149443216939358300530020977112481288105881189462135048 (-240056928201359977986501/61515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381485355299671591756168752058381976881222670966612975480507939908087552999015204161612547949150439181240427514140775720522402672608147505840827959060733181280084226018879969954778029022879028262534641116147097129242132537322789724709841652338957 (-7666685207078125585706037/1968500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386214175691426793815464213530254670810626520221191310609522690742798979679172152256022418182786077700537975554767922927929424804079314164445385175210916159781239959847196537953234551645283509792682005433377959913254812728119186832380281123066120 (-1535481369767101324184217/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377067248752329046323018322796643264448130014792922674724606491225825550750634701491232788875695206286270942367539243296122636770645006413836170381467931380790288538329401211978873239171480321517987840988546717698891851646212358046156096524054797 (-3828334136503850384416359/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399769181109284671585937954853986785650373407353388004780397746500278939242999116785671082641852965894235706403806516267061778227041672391169896910311967418625815317085895209577473628953766189576967861890375980965997986995880722290432315696435471 (-1927034818687637800219617/492125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3363318714634329451938265458432117501355680105013879018411583019281402696372560644543234443371387221999117452041768483025551300249930363370651755118899680362292418551182033128820806935896838863212822597177092884018868411561323453775264701982789903 (-152509934995761843638709/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399592765243058275640555875313162007062105002111079088457333112003471400250246276642939786484612791059531469268212304062873022460433611558942160202021247198954992896119915574915972168730734760784439603927579094462412435261210291243255341373935746 (-1541547851465705161001217/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399805907282527994907075544614844901581766212591283637117537008474386419843566158947716573631795598649831355667358373474042708052420619025828943519149164293794844693562690417333298350697311739976515744083822167442968465713603597165422041427955985 (-1541644479681758815789719/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357422158215015727817568862686405694661719412462570226687395238567822165545651469908175271764617717981080174204721787174014226306129329083274382380872908867676053727414511533961821889066351030472790289134419365774844799786267340437331767951184145 (-1522425567765185564627403/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3391914676858254616795557331173313038453818659938715446008886621284349024583898646939557774828903436069495791011869263791485562111010115686906790117575242132925800204879536222141275543624428646195801562897661905025855482452588033062981293893570826 (-153806623357185491570901/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373785179117058069115731320383509451603641120476550695774224729444854540809174491017951018791130156549746314458882035145189227423752369032573687687563290490949849367090075058349683720995204623068319403078584816708040308873110661088616490643030145 (-1529845394131644412990551/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268938778802612580941918279900013846975464635077671010643356285492917359547132817988746486480474736643209932715876570910758054750495032254098222358202764666828805188172278824224248050933988252989852408554838491276810837689891679616490568105414927 (-7679744342264214255647259/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3370567419355359717851593334688613767739734935252793706244622103231549833287998786097354744436644916327497615488780598760508079036074971911197902196323197563692977338456656786469824455681950167110213647736277207393165745079593083868523462885200143 (-1528386285394268134733037/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3374457736932180923196753320911808280405249301757352807768112546463191509870646092294825210893983979949183496421026503981171233496568074273033043323319759546794861634742009584400582073437622209935956807828607547550330097890457562106285566463729794 (-1530150330385172915768769/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353480033291683662813489210111251825609469346372156564030187753995769839886697296230402356004792249058731615839338885773392558036057761322560421756145388376844333534747995045496129054372849935763819926540761313950937087544206812127975614253191441 (-1520638011384146241875007/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399517932409208400713210422979232898258042280417971226915521626714900678309279719718987215442311374377883291255415721528925227021308256758381871457746677845279483429661545755218082699760693676669191395032853698490596669471184955877059560481575183 (-1541513940625853314718619/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385114708671010923220869505865677692597876448442293056627025560656690583183686351201181244214244350262285667012199460159729643363165919156998414666419219736082172705747100536961854089405772547222764173424152495736982114587805113653271170139115791 (-7674914015126733512916567/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3075498846602963585875979853529166509710351791629598965231198636442845543838461215716070130477602478999809385502602941120624336877390336153359891752429442918566178522345799742729383304880870982951721541400960556997420632174356908291989439994806402 (-3845248870177686447926187/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198129805146361069030734072927716999187114758282825617011991319945029094194465929380363596517706313423710301023832772306436405233904991847906356371473981093893622811892389404346086310765182505319724566010539227681466326951009778933086779167297809 (-1536018831290393644385967/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2992169060939234589561555931955031872626674811359993368969027206032181444725070219209243757105335685140525776079727718096193704371196924218268331351847456635284531967679877478751793864404380655388026912926290192683305869620593756851733956116697361 (-385030125235504821100449/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2747272191595708890656132595219290794880637864452343771651802303508696978617843547968621723641971285260604037638873066613447041729934956045324975405319986659543066721912023934992904879936591160018142412462651146958521631507345036468276014355935362 (-153999243864346477641873/39370000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399963907968269733288552645754796388224398278804616984792097377323933804058806950219956200782157905596845052701709836197414314431978934488108445653086614555314692550946801555544528832957032363422039126890505689688416341201806926967677774547472658 (-1541716169713925291798427/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3371489168162979847784448103058406226451899960798689029701722721041513608662051283717690469011743261322038910450268789847955271869224788339268334074670802983965713344874555798785091822136200942903803762258483723116513906553192823287758196514910337 (-239747772284155389202923/61515625000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3398084752103972731890826673789072470055462626340601818616931636058366898898285917904435746045863531259424801676148698176230772650484203471054719216361736949570451739682354609416773477911959392290600378218029829249307925062993063848603208253002009 (-1540864069875036793997343/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3085620892512075651709532531201571458762393955278617969838930421595327846261798636265940503619324102413830645536823406150960543931238855660859223270020149559409697899992418184674378857880191153692401158097922649747225649148682354823641359626883353 (-308122841905086050274417/78740000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3385077487606071370901486427537428831787359584872342861341908049191678595885881805509175817704433077857939947362974738134920332640779115520416986130905384953461313596168829672836766406720209376661526778421005407479972894776202905000149191798083712 (-306993183302478205221399/78740000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2581160439329003015426384601822503904946279997466389953798386595257690130945171187900563643192409903830844170896774504746601636867173729389992865494012704355521882499505018681659732166332475762232076848855409190113303307324399579097749736245436699 (-1921488285977762362880991/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474627213691558075141305911302211902334097067324627058492197525909801017347216347356065642016336908256431468053196573149292800478235240291171509552258334121855145597574776923152250164435022149742008548761245379845703922158945002415287873516097819 (-481425242805914346121863/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1988225566877920885020853080135920727236204588332233519896014037447479770070638952566068865245576658950791753317261858421527055680589181013884779732621078581241055066749266552688216808923558998032312925217240869395443210661584089113190973559025950 (-7484651177098267272379677/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2660959407162796112008266497713405648842917512912029252372598669722434832387446072814689126649064294683975056169091508922316764143728673087511333071276892151679011526412045879440429990048621513935667324879085984454411055873175307226539494816174358 (-308312587378145755395681/78740000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399397152788406700334583958055885574236755590764407003642560161371418742914640369785220264826871622124559009473325751884186755162466852351189776117352155488986423663738370874773371884252028194485701202097312711060576370534554206237181272432136479 (-1541459152129052957434389/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3354415586972934081356618033458182910157488158514435797466695032915627132629777112487367333051818251572687665051072950005080904741124615981090836798259251319649849041613699565053368384316018323949792243520028454384826280329805641130243528890999072 (-1521062256002768556829611/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988950557165908102084961619168823330671587249360473504960513554894322037196630142207633474235000662696402265329795571351552096152640642355240175154282760557580219659735488362732421639752278689435847732955352895055659973062224985656077388113072416 (-957740333648884175132091/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3037186884083185423221930587299589187605651360092915006897197293635815029758826612338969433111643087433060147516293309522159855423527671895537523028271368244178054171407475855874643441432801043957367447235825125499863413635878256238274819177615648 (-770297197856096357860563/196850000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3156321380699135926478359125015967838158166342775399202567363583406997246000296905585376921617513709654611553897840563442354972401413652519548129798391616604157825834061395050829139720347183228749767748862593089860195544415686759291889985714184320 (-154105597397666400658041/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2334863417189229543960688294731254173278472889851243167721252617696305104629874559635839891827165607254772067226769681130588890723328494469541710684367917241251598698884687985264874928646761563857618881925449545427607410152183267349706602334212387 (-7689302199878591496831699/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2985863229087172362660613132016980557043424135479721626621841916471119616482964626391321860699946938539739156190938263435841602408349334981527645196412886819053064597019729193002980286539558841978903585452309641390325684097177823925097312685740316 (-768482675950529016394581/196850000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3050501241902038227006550685611818433867644413855616599067744246516496010303769828162944456425950322403533150977552741394108311581543653519551084009829550702081095158716676069869705373758430112200986938957530748014448902616071564587324062791455012 (-770210302363280680823391/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2148600195992281348122154698630385187836562554479492627087690015582368542748754054268849052220605564229024195832790704538362484131019917275334724111131493990801020531418164362881565653372053618086403988555098555965413858384677546846069498264801573 (-192712855553554006945197/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2817055671516660517676589845215527652019282997928736750134370096341435668065690311645336508805383673509288871469366701148825186576739585516371219431090323935963898100291633452612584174359279606450198189176475621129739058848518071990493168922296451 (-385401708720557016963567/98425000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3225079366884786557697015937352257633654671604923865027638773023395131048329302979571599009357747803777444229647259815118040022744818457237401367839599074577307904131213319339601851425569843323574425874112269189918214183623402669833340735066570882 (-768899622849026274908259/196850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3074710093426961710152076137206539051499986397921269709729436047061249052087089745294139187373971512909162283011510232738288668647388917355020495863430172244276003931437367339491245860618887924629853575688297820915096100437889056000585845695651969 (-7676570780621684485934343/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1546042545212749403225731696066501631827249042269974480609045907281855470879269857681748089832213985092070960008736342184914429193757659740165998038399162079075217648659104530758725338341078731869550301189693625464525456374105851315169871278321947 (-7693025788150056216394353/1968500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2316544089412146934921379978675261812871524932286506609220917281233958909552788419851334475573516696620725657331263946523572443061330206989329776523381296347415133857087058126067553064545258518590669674788821615746974589022910284926297733340909863 (-7709498176456405608722163/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478432629621466347514298422333738583269306875522091653390306363805461426294370432735724182974697077323363679035024697869443291675178027972909153375877605451997671326254811053729602338687575495690738766465938783595361393935757317482771308320129320 (-7710240368308474530125343/1968500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2538991212788323203860459405416418465552485051728952533663881649432871503742491112275648469459146737162336510172841139222690365070117734897769303855659859577902371038748679399259335559219663546978438678492067737972488420515453815522281559150907687 (-1537593573872900071093581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747467789352811396601574122009926714375058630316676982229577517154900428440996247246629290501389059354513289768819758590879283836279383390604746289206094624466586743084135905459215796907658841114961130887398016822229728866928767352398810424525096 (-7698055377074749723370883/1968500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2611385142218952594335553579595774529109358068605671995514037947274419805446193265725675985851665618478390756970717129876140739392286845527856775255943212752123470739138101946335851927185628761401752899009011958317322729263136932400536941903544618 (-76497100894117891425387/19685000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2188273996272249683452046954411513728685148443174350877532095502214486195299605268777024953522134285152238817445803164230617348800455273861129698360781840585667173416559022290668376768675755905819064453402305125323921237345798891031484564326928682 (-7625301114204104654540661/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340018547706855328850346065099223062019970106388585337297420816690364345207528795428230935205063715056837804268249172582702077566498970612525407384468139599890509222611046923784445317116032174397439763300848512903074453897327537633375254957609258 (-762098008627063971884001/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 939494608733766737537270799420974244624472527991750291730484044989797724370838392895751688987265765511664693090843912715706608009116190688742715870822472060516573606026165254783171284922624528725675669534398260881195485313259893729047163854655789 (-481453350669476874970083/123031250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268383301944035802366332262342826035175766140414430029502096287702116654780830748243848405905820914835982935023691598801902134921056296640151378294176677097381466637368842115090775082920912577360223468480449227289279932568612827732958401471795481 (-1519043513651741074259817/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3100141848380103216336041003841104214626218855796541940098706375101771301576629335101317146521950975148293094368806428019029156111488833126131312452401453539443180000364507798502428797140667107608454822024584312342435140948573213657758515545592095 (-49198430256745373195391/12700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306051875863666267478191306510104055359158824584816115702364987990868572906069838755812167600845881715102289337878467326314026795397271343658318128772730096084786484266711330665588527421575794967089208799735120550584321063423706492278969179058464 (-3831587432689841773765881/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2111887489012207778879753425724220105352037250597586365940275311148119572635939794151384280615170021218470898652498256709136370613054337809115239969500177020847737183891442705055812351802508283300446094667618526193068922256022413479426618630426898 (-7642991684739808341756147/1968500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2585652467067596753564570810775250356536620587175854569310750354273044364671733993582085815256975522968271997209203954356711627157218702636098887613802009384304045959275997388850923946623689778057746051785777778331606721191203352515399486664167702 (-154201873431973363396977/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1947466521202070030622508571927740643352438548353873962070254370485168571513299030799440583663705060434255912688964170863501671080928047325492923539377032733980927612014161817198085525436711179549914259573546948427484264445446406382146370889404694 (-7617703332505243586862921/1968500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2394787977301853652133945783827534027693121579824924594052240234291979365885649119817852828605345131024934543319796045313697475528075694972908561778784176888280523963975839586210212238016331655560484241860260099529846875372024824516578230313505042 (-307767731704046437095993/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203284582356328962248386297234897446534985966185162111365353684089777840080478622481513934697202992962989211426031318740143125696410865147553148259431282897666141360924930202296848134915044385286790701846997972931211291169689747637694145765572738 (-1518202933361792556005067/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1818674708026662417051277852622042071225018928597855042129347794105972647689000457060655760874821602208025826540175845590618320240942538842452990125796482327820223423454694180327229750749322575738195002341053264451564024149886425044061438559736086 (-1530183791812288585968333/393700000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤514) (j : Fin n) :
    Fin 514 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[734612981926966993558828, 670209881780553874196382, 359840697272153671248739, 473274965959753455909572, 737613748325362693701444, 741103533657234571810134, 619011036837407483542393, 604469812228935738155736, 667468126339432398520912, 377204504890460773222299, 735708959842555937079269, 732493713987200765346832, 692206309035175853843843, 925202340985242104820763, 180506659200308325174956, 483201151774509912287146, 482799214507462102948139, 344812599659667470413587, 692101339085835408774367, 353186592810837439439297, 329341924284437726616998, 482835747705474668908607, 749422799015735154868993, 671934274014176919374175, 292652502317029052268638, 551902627029029343278934, 918047296458579795444203, 1122784716117397866892095, 689414526625218306936416, 967123953120817567993617, 536723659516973149218290, 489083663513636741673152, 358917657494847668015891, 406858455654660638610401, 661094253808282393543641, 340052597270273498753487, 456531915555246927820441, 486648242949183177883532, 486713076755886569651028, 345164150652004018095356, 821829476053188498349258, 259966169247100678266780, 677359003592852628792747, 765741321976792790922637, 492343278802630077073636, 490278054164748971822254, 338506659427783910693246, 526265778447743562238242, 434072788119774703377613, 427577462394310740611178, 802683683309930913184745, 799374019916640883287232, 442296180768145297857614, 816190717241987020197665, 809549416810762835300815, 258244064760990228551058, 401156808085977840241452, 805289191115986356823500, 811760597726764572588507, 420213772084991618877306, 258980188662742846072370, 821749329387747886751956, 237875618264475726042083, 822439407004351187994518, 825541500282278656053543, 245467462327937412520119, 859759075781713978035545, 360132708249571378844094, 874505914609999763490926, 372204264598309111721363, 869056364923437756171611, 875874792764276612958617, 210173399890762039890643, 375276836521227407965333, 873524242019983890418979, 217672451716640330398235, 905841816275834856944177, 210440067953649550364286, 908669122148911550288324, 516938391405124809933927, 770626376276691550035477, 117090660560246449430165, 783811763188534031683139, 238659640214272742522017, 486041589968970982976835, 905398053701040441812552, 497018429626296431497086, 765626768490439205235572, 1006365240640785996057810, 179472109713858984756140, 165170441023279985914839, 223096856152867013607725, 934028139991638117454569, 196575139242537325966306, 539808516358602054476522, 1057943403525393012131121, 533547901093749303908246, 759473837883491713371727, 734322350627075981887893, 830375447684548630255750, 184233260835388780334943, 42933561385190749077722, 94799355763272387579584, 605718496768162419556476, 706843493393797722086973, 519337495649637112434652, 704823040589616313984789, 310005862663322990932048, 487250753750104968910469, 660092586591945642582882, 224031606035248583820850, 798820027317443793966642, 876466132713392135812102, 418506079963811532835045, 731886983727341270491008, 655901897000611206705943, 715991085246384110625177, 757840784241032914215243, 119294396693795979841158, 392423788351198340389164, 824530645796867966649387, 155786398068268413059083, 243510232610136131457252, 799251431059128616963137, 772889466472930472857528, 771981234701170982674782, 224520678824896746028348, 611326416852595278899255, 1124916343503890559973262, 402283731921778782301, 1055784140001595140484461, 90397409706994163089122, 565193416893608045014677, 112293920027201052366, 774333452029610531663622, 816849936156709031196734, 796122389210273676187610, 654643386432523932564891, 789954656268337708410313, 327197666811758093730563, 728629753193940801959009, 345052077011082742657365, 110596294776853265074872, 342220990674262489320043, 498220184576445149236028, 70901818542824880536088, 473677245543727150275419, 76523693263419422222814, 402256016708255682337144, 412242414237033969442023, 473859336045876350326143, 205700893087406983742994, 869084883002529425228887, 516417937361405317422640, 214671486430042203279495, 254725543926889402738350, 1084685742316407635406885, 293536466645403051514340, 1149285555149920519079170, 1051152692176708160938606, 98076875697298778565013, 746067094865180133592940, 1095718746785200259954590, 1121372439181865448458014, 1058139346231235124379812, 323382668063248129580938, 1047206317945740986778383, 16709529816687559511304, 210945385017198491771009, 1173109341302760105169234, 277368687866440262117538, 1138994235449766834449894, 69927882499589178438482, 1043867921650696643817297, 30140452897135789275615, 1180379217537126348616316, 225916683683394554036229, 947909008453972709605624, 1120418288428495150772805, 52658469396131083738717, 263662343149443429408191, 33943907083331151915045, 404449856153096675412430, 1105805350414717554585266, 359395287675232331078789, 1522023614594205935773, 1123002619461459568950890, 1041982863045406609082737, 639065004774249425353828, 1505963329307831263333851, 356849563155835859692, 1235292886439379131711132, 1341179160174208787645544, 964330551736024810379610, 10883871550223637672526, 741164585780799644461782, 889267061804737250857237, 183260856157922975803014, 837295936767798369869645, 876985901573468078126841, 46043188150799161320593, 173045358744866522215030, 25124814400185350691065, 195803975277364191259608, 34913243864368168747821, 982803222001601282142015, 264761111974889070364819, 1030295319698736699752698, 797566543618362730727511, 8895949105145152539667, 836543847211202176639448, 28852965606369935409843, 911743572505910608553307, 218760840398767648297583, 29286770652459154441209, 803485775168519132419817, 852467746646286558555168, 31407735671214814242, 215004910498063414369881, 97055585743404758288470, 368029788118173132759620, 201849969483636440177429, 442836852445927549017122, 80576319715700552361835, 90903253775702187869177, 502913782016861713975150, 762134941739308677912017, 637686126404323927122461, 706801490181860848008752, 903843160349189822472706, 70526916504547753622346, 629708216530700728257811, 412111361962195646557486, 40984994559681615209118, 1059415450016578983867926, 483384212792468324712964, 474229041987698720037806, 460653589029414314824360, 483078257546967558921424, 96680560284935985039845, 61358107863643754221200, 861957251453803036853785, 923159224503698072047950, 389013208272251700639104, 51658097954821322763499, 291033459443003567643458, 1141078659152444352671535, 1069632045469338870005902, 1075560745969794057242873, 1055545628571739773508007, 66828671946312436846500, 261691427234901136705134, 1113990610144659147546431, 1078100970367709755931430, 55647440847187574884011, 746424374425818408342394, 579929789633157039830048, 1012672265408743849420835, 1518998528033242893474070, 153546985020538131577, 1256739275893956940427533, 341967441333377277576942, 14594447209006127777693, 1027059734491381429331397, 205970645115452941768, 41930486762708737076871, 568903009912699948414735, 193730845835550421785291, 849893495856415201159131, 282807650313003703649260, 764124596198238967008816, 980918268185226289195656, 610884060273444918225189, 393722050900297484354137, 852150123767715128727583, 93911191264141526226877, 721730033234824552209811, 251732705646577720006212, 67013536582985668260958, 906293009991231703555150, 18168703208237913685496, 1106682777017920955111058, 1013978124392881046807101, 436777434283644930231189, 642373768622568579776516, 666214690235236827073271, 909940277335998983914737, 775074024724737282686612, 416441323353864580656878, 47822514119258369955, 1111170307915198062372297, 418677432814545624180658, 536448205729846333055189, 244071516928205569030, 604511898956279132481700, 1097561078396151677519339, 423639120654877020430224, 886105715179197778987843, 5126369002309389167481, 53463305732924007361638, 452792780236006234661722, 24998321852123610938684, 872152818881102813760757, 533950401815705641483719, 458425446586067094869618, 485253190850659544512460, 343408687321865247997699, 885329630855689885630220, 75535735260789339660035, 911696994898079697876, 1311154721132429930002786, 11518031074893321947, 1334451178544229585844797, 1398650657333174923670799, 101545224327080491115390, 1311387179251893943748047, 119015407562514424341276, 1326130706316930654660025, 1339254696908511372387015, 3888648190892607193115, 4061787240317487912619, 1222347180807150525652206, 1408531446661034152719816, 1410609422934393621664314, 43240797070350923449105, 911050183438166834953, 56055536890963611908620, 1508182448808872231047971, 1487023240798146012474942, 1507204412710115082249728, 29922949773816214942192, 1638652612869900117504394, 4240384087167730811, 55926679173111616834406, 57833214839437921781121, 72965852055178368457, 16554230162902206756983, 1588295217209397635687163, 1507150982290175543979199, 135101492070961790741621, 1456759898156988860125910, 1422930497052986839466531, 1627832103411846767210120, 94853147032560643569069, 1532879848874670100167330, 1070527328247677659, 98231095970379303739244, 1088792389634268210053388, 597239031939809966008, 936234688015027019392278, 1095533485812437701739858, 44386185305068307901531, 1241795921649220292322074, 44793133032786964368342, 1510688974380600074963093, 63875640013337195919002, 155059710912219680325, 22122785175545775845377, 1181669350202543983288762, 1323973499744666485472467, 3654896248003455493523, 178455103689553669585167, 98058391935181661906035, 1289089895467745044552783, 3845650423070940662305, 92451734189058626272334, 1136830165535695568938702, 1148710098541507619770431, 886443128085631013731, 1178016917256194573640414, 1186520609644954996100151, 1170024806897584822471773, 175648746790767320936692, 448621281241262895908, 86154118199932002635529, 42379120423930013705, 1401183734082076099495390, 1288009911780611309335775, 1156817262479589978468195, 1164775609381219797923019, 1181025281390759400368649, 1321715683365771202620470, 1315236246722842345410601, 128114821205593385155106, 672864537512701580013, 1205548214365531394053341, 1420282128028805848283913, 341968842625683882952940, 1025016110387927315771681, 1004038432533435293219598, 1568624412728238172091296, 324225815014914501279053, 7948699352359580583608, 2819893507640288601363, 387312959738973434707206, 1256478088380405897437566, 1125850172893363734030928, 1629416252300516756911347, 1644674033506874493798571, 332766766776312581742184, 275054505683534690428855, 899358331884495391788671, 331271408851053315713930, 1703156733430794625956212, 284625880786618219261519, 1233150880168651325004699, 1225248540003285024116073, 220083621529978684138872, 2675299826092179406, 259005709905144383768771, 239930932514294141386799, 325151636005578625896, 1249189009090898006614422, 1261026022147595287338644, 1245594650198290111844377, 321181633135147388267930, 84676961981554869628, 1231144580582474145499179, 211118522138125223114172, 1020953557347740204243239, 1281333955869915787582975, 824357924078868118394492, 1008303017933459225693122, 1378256085611778332863655, 289139098770823437617427, 1292845769029670788401835, 339432002514177292436515, 131389915788216220577, 1171479055246409680127701, 1125005600043838176288361, 1197731802750876743499963, 883484170093251411740615, 4205020675987797646367, 1216629951710350712766519, 1378437328426449787686821, 10854890723185219898678, 332734338290167137857583, 306180250632243680073634, 237131205375023496614331, 1332162449251298572411225, 194345550604375010822318, 1864634395200421181, 1240708244602541584348460, 44036464018346967218, 1246717253470162282470895, 1142057854398183311203028, 325943109780466555532303, 986089390170612679527284, 1371410307873859655384565, 69941666036785806230, 1604743283197291920418695, 1222258978777097709588646, 17212656708910905378417, 1393652994795789090148555, 39168318223373863158582, 2312299397917844537687, 309196475151521322456345, 1044758535272697685286149, 329261109000202635971024, 364064026568666591835873, 1581660858081333909575124, 1651921263152734262114064, 1037162890497373528687276, 1066756457825129555627172, 1069648669627901937236132, 3656694188556132022315, 4353329794429441559974, 329732060629549033598430, 1737416715099430296348091, 912567166943561124316232, 25001235552789465109100, 294620358430642735542220, 297320212165312920043147, 8160062007842859757267, 1442339158207518238670816, 338736971382566548345702, 1562227519493338460699924, 1390991130724463533148347, 1389298212064398189474664, 44529961182567856698024, 42453531782224819485664, 1486143041328174805318465, 510968131652868784320336, 1389069230558496440103563, 1468670946425313401841856, 1290482409303048371815174, 1068538387477482092384859, 1600974004529134575836952, 580690248273469227927084, 583142836880358141525847, 45945299103176457961314, 988273258934659186927956, 188948635613519013420602, 1090082910314030479085694, 1044326044694125007975350, 1070729104853918068218088, 44834475962272242915468, 98189701049525825801903, 162124944659162206991900, 435708406561545856097515, 910999211479713744828364, 320599066799663527321000, 314779930096415637527389, 787187511853066254456108, 13714440212434766488420, 27921513557588618868476, 393641273941335593183547, 378682549470774522412942, 523269268998642764958600, 66424354672505529512680, 1159612340445322896438595, 2540813935681229693908, 832930309803615412309216, 935637204523536844088237]

private def directSupportCoeff (j : Fin 514) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 514) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 514) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^16 ≤ (100000000:ℕ)^5 * (directSupportUpper j i)^11) ∧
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

private theorem supportThrough514 : ∀ j : Fin 2,directSupportValid (supportIndex 512 (by decide) j) := by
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
  by_cases h514 : j.val<514
  · let offset : Fin 2 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough514 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 514 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399766185712175835362454506503534820455428048187442040144386764121515661777801882957929346393058535280658860586501217493838349066318973999092964945128518217728048573275952087755946775557896917639912273132038361873692398505452171177503773237530880 (-1541626488139201158233553/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400464686270951659065609969971574990296892809256381637496680596880091967520456223758276928356912028619783696858971455342841945924860896241062530884921010648626710674692502816508544195802822385523714893514304410045641942356321229386951261285863683 (-308388645489340816014219/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400291474177284753932596599340359003852010385656814555762339842553180451239456419136646908114530096214625241566289803281375636513494391252331074462690327354734411703424073309924925147396931265947071746987139501161246275060508346112596198971494658 (-30837293417738228200107/7874000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385196652317127621438871094855557244780785666298661384888437861080571688747315772313751896900269031623800998336436904121020863348178073704179493818847293676372647736815887717193899316983066412235088965557131342370490485051440532246275513731453058 (-1535019920028935067539847/393700000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 514 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400166188437354463030001117153258889588314952034865122380761147737978331291479467735860473471220602296349359558176160492784214545679859364662326000448327978504136322487511881910181787898838400266345314066704443760521696462609469842677849618206982 (-1541807883106504517384097/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400437883978563182768808379028996874601725928904194740130344992932595649054004973807562156868202124170187231895924436782073080853967122841911300712472072547632810181198790571907382149979660196867367049910341863878309575371100775412379096911008004 (-1541931055715517070958907/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399371652842586621774251719245890192411026427705222255160690430162663600471617852582729917950351789686875914713187976074312780899338580755572429249303586513624303195869296011865956300497732506071931124687538258893011985181253893311705790286483714 (-1541447572701713024140719/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384578298166203727617123260519966283343036296222278786701125559902296943749454556621643588313749829683035704615436459940447074546419906829130820182610202922172266883710171752864046058951725521340263196149884346246670001141452038843203010472288386 (-767369758560265591254369/196850000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 514 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3391432365829920020086365774580784293383285846630654412896938491461887720811042321179204490544122603299192698573091149323173757394142390956108951400900931466030722096161729716866435427329933327208818264535547516087351038473011214194237880715006216 (-96115468027062518227299/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391432365829920020086365774580784293383285846630654412896938491461887720811042321179204490544122603299192698573091149323173757394142390956108951400900931466030722096161729883174770942654219167309720319307138694467673646424299430418266160708014344 (-1537847488281590242217331/393700000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 514 47 4 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 514 47 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3387013608109293281502706329237604734449015943341583364959987397113107534590131144333049723721536099153117296336478978783776752134423733197689623544266866597428921688762756750146729598424256753661079196479042057292523242859441353339248781804867712 (-1535843853550862920053699/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387013608109293281502706329237604734449015943341583364959987397113107534590131144333049723721536099153117296336478978783776752134423733197689623544266866597428921688762756913211394295460314359341483329333825667198256889240382147511895393409077376 (-1535843855753134682745459/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3382537911796674037321187670341727369413823151226201023363621585483720058668126028500970344948162805644338101626280494296378187956531635887829660013120897586059653910043339251343820805398979983107738010221551546055747915500960341071239082604380288 (-153381429080260235516883/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382537911796674037321187670341727369413823151226201023363621585483720058668126028500970344948162805644338101626280494296378187956531635887829660013120897586059653910043339416032465069837523529843649013911041891140286447362361353918113674071261312 (-153381430181396116862763/39370000000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 514 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3400304679971494191304514149218697088695023528499970135508396267377347769503460351315508464259863565760374577760804142252679543431269141449326663606113524793331000181078524508558681224993217065000851088735959667534199643525919030774756793561702530 (-770935325686316206052961/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395655302720443085283480283720319555127338596023151318432262324004569282449648053734978766251993270869311364143095106408903457730236255488503821863086988166630570818473042801556827424828669015479301146604783921893003962420730785879825302803378304 (-38494060378337155168059/9842500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 514 47 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 514 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3388161548469004111172715867623033168195117008300579732340098580530878909282150051179077281533060956648211066686285244653616098717065022693297275404497003452851291018407637171944880136387964169149443216939358300530020977112481288105881189462135048 (-240056928201359977986501/61515625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381485355299671591756168752058381976881222670966612975480507939908087552999015204161612547949150439181240427514140775720522402672608147505840827959060733181280084226018879969954778029022879028262534641116147097129242132537322789724709841652338957 (-7666685207078125585706037/1968500000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 514 47 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3386214175691426793815464213530254670810626520221191310609522690742798979679172152256022418182786077700537975554767922927929424804079314164445385175210916159781239959847196537953234551645283509792682005433377959913254812728119186832380281123066120 (-1535481369767101324184217/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377067248752329046323018322796643264448130014792922674724606491225825550750634701491232788875695206286270942367539243296122636770645006413836170381467931380790288538329401211978873239171480321517987840988546717698891851646212358046156096524054797 (-3828334136503850384416359/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399769181109284671585937954853986785650373407353388004780397746500278939242999116785671082641852965894235706403806516267061778227041672391169896910311967418625815317085895209577473628953766189576967861890375980965997986995880722290432315696435471 (-1927034818687637800219617/492125000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 514 47 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3363318714634329451938265458432117501355680105013879018411583019281402696372560644543234443371387221999117452041768483025551300249930363370651755118899680362292418551182033128820806935896838863212822597177092884018868411561323453775264701982789903 (-152509934995761843638709/39370000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3399592765243058275640555875313162007062105002111079088457333112003471400250246276642939786484612791059531469268212304062873022460433611558942160202021247198954992896119915574915972168730734760784439603927579094462412435261210291243255341373935746 (-1541547851465705161001217/393700000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3399805907282527994907075544614844901581766212591283637117537008474386419843566158947716573631795598649831355667358373474042708052420619025828943519149164293794844693562690417333298350697311739976515744083822167442968465713603597165422041427955985 (-1541644479681758815789719/393700000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3357422158215015727817568862686405694661719412462570226687395238567822165545651469908175271764617717981080174204721787174014226306129329083274382380872908867676053727414511533961821889066351030472790289134419365774844799786267340437331767951184145 (-1522425567765185564627403/393700000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 514 47 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3391914676858254616795557331173313038453818659938715446008886621284349024583898646939557774828903436069495791011869263791485562111010115686906790117575242132925800204879536222141275543624428646195801562897661905025855482452588033062981293893570826 (-153806623357185491570901/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3373785179117058069115731320383509451603641120476550695774224729444854540809174491017951018791130156549746314458882035145189227423752369032573687687563290490949849367090075058349683720995204623068319403078584816708040308873110661088616490643030145 (-1529845394131644412990551/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268938778802612580941918279900013846975464635077671010643356285492917359547132817988746486480474736643209932715876570910758054750495032254098222358202764666828805188172278824224248050933988252989852408554838491276810837689891679616490568105414927 (-7679744342264214255647259/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3370567419355359717851593334688613767739734935252793706244622103231549833287998786097354744436644916327497615488780598760508079036074971911197902196323197563692977338456656786469824455681950167110213647736277207393165745079593083868523462885200143 (-1528386285394268134733037/393700000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3374457736932180923196753320911808280405249301757352807768112546463191509870646092294825210893983979949183496421026503981171233496568074273033043323319759546794861634742009584400582073437622209935956807828607547550330097890457562106285566463729794 (-1530150330385172915768769/393700000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 3353480033291683662813489210111251825609469346372156564030187753995769839886697296230402356004792249058731615839338885773392558036057761322560421756145388376844333534747995045496129054372849935763819926540761313950937087544206812127975614253191441 (-1520638011384146241875007/393700000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399517932409208400713210422979232898258042280417971226915521626714900678309279719718987215442311374377883291255415721528925227021308256758381871457746677845279483429661545755218082699760693676669191395032853698490596669471184955877059560481575183 (-1541513940625853314718619/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385114708671010923220869505865677692597876448442293056627025560656690583183686351201181244214244350262285667012199460159729643363165919156998414666419219736082172705747100536961854089405772547222764173424152495736982114587805113653271170139115791 (-7674914015126733512916567/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3075498846602963585875979853529166509710351791629598965231198636442845543838461215716070130477602478999809385502602941120624336877390336153359891752429442918566178522345799742729383304880870982951721541400960556997420632174356908291989439994806402 (-3845248870177686447926187/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198129805146361069030734072927716999187114758282825617011991319945029094194465929380363596517706313423710301023832772306436405233904991847906356371473981093893622811892389404346086310765182505319724566010539227681466326951009778933086779167297809 (-1536018831290393644385967/393700000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2992169060939234589561555931955031872626674811359993368969027206032181444725070219209243757105335685140525776079727718096193704371196924218268331351847456635284531967679877478751793864404380655388026912926290192683305869620593756851733956116697361 (-385030125235504821100449/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2747272191595708890656132595219290794880637864452343771651802303508696978617843547968621723641971285260604037638873066613447041729934956045324975405319986659543066721912023934992904879936591160018142412462651146958521631507345036468276014355935362 (-153999243864346477641873/39370000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree25 packedTree28

private theorem packedTree29OK : packedTree29.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 514 47 4 :=
  .split 1 false packedTree20 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 514 47 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3399963907968269733288552645754796388224398278804616984792097377323933804058806950219956200782157905596845052701709836197414314431978934488108445653086614555314692550946801555544528832957032363422039126890505689688416341201806926967677774547472658 (-1541716169713925291798427/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3371489168162979847784448103058406226451899960798689029701722721041513608662051283717690469011743261322038910450268789847955271869224788339268334074670802983965713344874555798785091822136200942903803762258483723116513906553192823287758196514910337 (-239747772284155389202923/61515625000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3398084752103972731890826673789072470055462626340601818616931636058366898898285917904435746045863531259424801676148698176230772650484203471054719216361736949570451739682354609416773477911959392290600378218029829249307925062993063848603208253002009 (-1540864069875036793997343/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3085620892512075651709532531201571458762393955278617969838930421595327846261798636265940503619324102413830645536823406150960543931238855660859223270020149559409697899992418184674378857880191153692401158097922649747225649148682354823641359626883353 (-308122841905086050274417/78740000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 514 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3385077487606071370901486427537428831787359584872342861341908049191678595885881805509175817704433077857939947362974738134920332640779115520416986130905384953461313596168829672836766406720209376661526778421005407479972894776202905000149191798083712 (-306993183302478205221399/78740000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2581160439329003015426384601822503904946279997466389953798386595257690130945171187900563643192409903830844170896774504746601636867173729389992865494012704355521882499505018681659732166332475762232076848855409190113303307324399579097749736245436699 (-1921488285977762362880991/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474627213691558075141305911302211902334097067324627058492197525909801017347216347356065642016336908256431468053196573149292800478235240291171509552258334121855145597574776923152250164435022149742008548761245379845703922158945002415287873516097819 (-481425242805914346121863/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1988225566877920885020853080135920727236204588332233519896014037447479770070638952566068865245576658950791753317261858421527055680589181013884779732621078581241055066749266552688216808923558998032312925217240869395443210661584089113190973559025950 (-7484651177098267272379677/1968500000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 2660959407162796112008266497713405648842917512912029252372598669722434832387446072814689126649064294683975056169091508922316764143728673087511333071276892151679011526412045879440429990048621513935667324879085984454411055873175307226539494816174358 (-308312587378145755395681/78740000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 514 47 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree32 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree31 packedTree36

private theorem packedTree37OK : packedTree37.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 514 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3399397152788406700334583958055885574236755590764407003642560161371418742914640369785220264826871622124559009473325751884186755162466852351189776117352155488986423663738370874773371884252028194485701202097312711060576370534554206237181272432136479 (-1541459152129052957434389/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3354415586972934081356618033458182910157488158514435797466695032915627132629777112487367333051818251572687665051072950005080904741124615981090836798259251319649849041613699565053368384316018323949792243520028454384826280329805641130243528890999072 (-1521062256002768556829611/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988950557165908102084961619168823330671587249360473504960513554894322037196630142207633474235000662696402265329795571351552096152640642355240175154282760557580219659735488362732421639752278689435847732955352895055659973062224985656077388113072416 (-957740333648884175132091/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3037186884083185423221930587299589187605651360092915006897197293635815029758826612338969433111643087433060147516293309522159855423527671895537523028271368244178054171407475855874643441432801043957367447235825125499863413635878256238274819177615648 (-770297197856096357860563/196850000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 514 47 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3156321380699135926478359125015967838158166342775399202567363583406997246000296905585376921617513709654611553897840563442354972401413652519548129798391616604157825834061395050829139720347183228749767748862593089860195544415686759291889985714184320 (-154105597397666400658041/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2334863417189229543960688294731254173278472889851243167721252617696305104629874559635839891827165607254772067226769681130588890723328494469541710684367917241251598698884687985264874928646761563857618881925449545427607410152183267349706602334212387 (-7689302199878591496831699/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2985863229087172362660613132016980557043424135479721626621841916471119616482964626391321860699946938539739156190938263435841602408349334981527645196412886819053064597019729193002980286539558841978903585452309641390325684097177823925097312685740316 (-768482675950529016394581/196850000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 514 47 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3050501241902038227006550685611818433867644413855616599067744246516496010303769828162944456425950322403533150977552741394108311581543653519551084009829550702081095158716676069869705373758430112200986938957530748014448902616071564587324062791455012 (-770210302363280680823391/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2148600195992281348122154698630385187836562554479492627087690015582368542748754054268849052220605564229024195832790704538362484131019917275334724111131493990801020531418164362881565653372053618086403988555098555965413858384677546846069498264801573 (-192712855553554006945197/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2817055671516660517676589845215527652019282997928736750134370096341435668065690311645336508805383673509288871469366701148825186576739585516371219431090323935963898100291633452612584174359279606450198189176475621129739058848518071990493168922296451 (-385401708720557016963567/98425000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree38 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 514 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3225079366884786557697015937352257633654671604923865027638773023395131048329302979571599009357747803777444229647259815118040022744818457237401367839599074577307904131213319339601851425569843323574425874112269189918214183623402669833340735066570882 (-768899622849026274908259/196850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3074710093426961710152076137206539051499986397921269709729436047061249052087089745294139187373971512909162283011510232738288668647388917355020495863430172244276003931437367339491245860618887924629853575688297820915096100437889056000585845695651969 (-7676570780621684485934343/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1546042545212749403225731696066501631827249042269974480609045907281855470879269857681748089832213985092070960008736342184914429193757659740165998038399162079075217648659104530758725338341078731869550301189693625464525456374105851315169871278321947 (-7693025788150056216394353/1968500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2316544089412146934921379978675261812871524932286506609220917281233958909552788419851334475573516696620725657331263946523572443061330206989329776523381296347415133857087058126067553064545258518590669674788821615746974589022910284926297733340909863 (-7709498176456405608722163/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478432629621466347514298422333738583269306875522091653390306363805461426294370432735724182974697077323363679035024697869443291675178027972909153375877605451997671326254811053729602338687575495690738766465938783595361393935757317482771308320129320 (-7710240368308474530125343/1968500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2538991212788323203860459405416418465552485051728952533663881649432871503742491112275648469459146737162336510172841139222690365070117734897769303855659859577902371038748679399259335559219663546978438678492067737972488420515453815522281559150907687 (-1537593573872900071093581/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747467789352811396601574122009926714375058630316676982229577517154900428440996247246629290501389059354513289768819758590879283836279383390604746289206094624466586743084135905459215796907658841114961130887398016822229728866928767352398810424525096 (-7698055377074749723370883/1968500000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 514 47 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2611385142218952594335553579595774529109358068605671995514037947274419805446193265725675985851665618478390756970717129876140739392286845527856775255943212752123470739138101946335851927185628761401752899009011958317322729263136932400536941903544618 (-76497100894117891425387/19685000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2188273996272249683452046954411513728685148443174350877532095502214486195299605268777024953522134285152238817445803164230617348800455273861129698360781840585667173416559022290668376768675755905819064453402305125323921237345798891031484564326928682 (-7625301114204104654540661/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340018547706855328850346065099223062019970106388585337297420816690364345207528795428230935205063715056837804268249172582702077566498970612525407384468139599890509222611046923784445317116032174397439763300848512903074453897327537633375254957609258 (-762098008627063971884001/196850000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 514 47 4 :=
  .leaf (decodeClippedLeaf 16 939494608733766737537270799420974244624472527991750291730484044989797724370838392895751688987265765511664693090843912715706608009116190688742715870822472060516573606026165254783171284922624528725675669534398260881195485313259893729047163854655789 (-481453350669476874970083/123031250000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 514 47 4 :=
  .split 2 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree42 packedTree49

private theorem packedTree50OK : packedTree50.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 514 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268383301944035802366332262342826035175766140414430029502096287702116654780830748243848405905820914835982935023691598801902134921056296640151378294176677097381466637368842115090775082920912577360223468480449227289279932568612827732958401471795481 (-1519043513651741074259817/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3100141848380103216336041003841104214626218855796541940098706375101771301576629335101317146521950975148293094368806428019029156111488833126131312452401453539443180000364507798502428797140667107608454822024584312342435140948573213657758515545592095 (-49198430256745373195391/12700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306051875863666267478191306510104055359158824584816115702364987990868572906069838755812167600845881715102289337878467326314026795397271343658318128772730096084786484266711330665588527421575794967089208799735120550584321063423706492278969179058464 (-3831587432689841773765881/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2111887489012207778879753425724220105352037250597586365940275311148119572635939794151384280615170021218470898652498256709136370613054337809115239969500177020847737183891442705055812351802508283300446094667618526193068922256022413479426618630426898 (-7642991684739808341756147/1968500000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 514 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2585652467067596753564570810775250356536620587175854569310750354273044364671733993582085815256975522968271997209203954356711627157218702636098887613802009384304045959275997388850923946623689778057746051785777778331606721191203352515399486664167702 (-154201873431973363396977/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1947466521202070030622508571927740643352438548353873962070254370485168571513299030799440583663705060434255912688964170863501671080928047325492923539377032733980927612014161817198085525436711179549914259573546948427484264445446406382146370889404694 (-7617703332505243586862921/1968500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 514 47 4 :=
  .split 0 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 514 47 4 :=
  .split 1 true packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 514 47 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2394787977301853652133945783827534027693121579824924594052240234291979365885649119817852828605345131024934543319796045313697475528075694972908561778784176888280523963975839586210212238016331655560484241860260099529846875372024824516578230313505042 (-307767731704046437095993/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2203284582356328962248386297234897446534985966185162111365353684089777840080478622481513934697202992962989211426031318740143125696410865147553148259431282897666141360924930202296848134915044385286790701846997972931211291169689747637694145765572738 (-1518202933361792556005067/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1818674708026662417051277852622042071225018928597855042129347794105972647689000457060655760874821602208025826540175845590618320240942538842452990125796482327820223423454694180327229750749322575738195002341053264451564024149886425044061438559736086 (-1530183791812288585968333/393700000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 514 47 4 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 514 47 4 :=
  .split 1 false packedTree37 packedTree56

private theorem packedTree57OK : packedTree57.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 514 47 4 :=
  .split 0 false packedTree30 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree57OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree58 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree58OK

private theorem numeric310Positive0TailsG2S3Grouped4Support16Direct (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (127/40:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^16 * (100000000:ℕ)^11 ≤
            (directSupportUpper j i)^11 * (100000000:ℕ)^16 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^11) (h.1 i).2
        convert H using 1
        rw [show (16:ℕ)=5+11 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (16/5:ℝ)) (m := 16) (n := 11) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG2S3Grouped4Support16Direct (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0TailsG2S3Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG2S3Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
