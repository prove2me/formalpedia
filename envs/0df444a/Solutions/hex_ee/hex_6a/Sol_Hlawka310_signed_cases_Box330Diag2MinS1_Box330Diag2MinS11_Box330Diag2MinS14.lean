-- Prove2me | solution 1 for Hlawka310.signed_cases_Box330Diag2MinS1_Box330Diag2MinS11_Box330Diag2MinS14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:42:26.58621+00:00
-- url     : https://prove2.me/submissions/7e3d86af-c81d-4339-8045-689c116d6e9b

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

private def supportWords_packet1 : Array ℕ := #[877255657149145923566836547299830416669393863605157528259916115629246991705850908192697436035606698113714852569528402920887154785131638952399773385224128374128262324404619590886895917326712218981279690183171349111232794741354036245267643688653621656485527033657020391862891241835738513123866381623256309737180755710374090599079020169614361461280880804886507192383607160951163027949676856813129997521832025663320436,
  960302261707101189063407927754474462600795510195056298368779648799488959951150201504809259856321767114005972560966260073028850449911418180846902305803539958867316372472104680955190062145871932822606051022413558685534100034937720370171611532756461539082349766526985150665259313558592610952253457567369718468482462268524429088738705235594968192448461358392991285527631030898539326577796617770893110007944040115692171,
  923342443145390416180381678844434393348679744625678558566453748591693545522048146509029025163644711230053596707348722194272861821639706091773276387620941119057746553220270059997388749722788900515909532680232811379356616565836611464440977853724749386993048858748391638773065215224285119634685122393125377503127010939636056261928504069020896216079260880890281917357347241880874116121334147973772105397469103642600846,
  960604147628600955329081695760057106976623345715231063008842091456821774100954607594110287805546211921715456865568729592919702691267966145057342900838132046515378677584989426106584139479440845063641426422373125306198713639103611433312233681043232820563880462551117302505268797526826656039078047372519262912494303821233598824211241736338892644549457858661990431581144017787381172533602162136720940136274307714819931,
  860795188106261629985373247938719887329661032435816122818268116715840713018330107481885097845516965522630385344477931429847258737593005222379944486272491793493381975040412954495817050128123225140870001612442843624708528380157377572668092451797807366703058879547250661003091678202354949892180762727003408745738169989035188815552607140065773189920880334042241927879881774067854452667192631643860982117939982023591534,
  986141307684908575581916722405317046642893795266515560513093113465897820361312610042592400608243127766920471661784602909413492057531319121258257230391962605660291087098663786355961247352577546728354841903929916703347224078782143403923503687288701454535381278732116292629366455014063202740793577938584995728238710305747939199119976903088720976081556112233191477124355944645309267990145158802450693019143510075603112,
  1000850086741812279987125618727225966179062718801559103160932355073152388012479113288142202192850073746034787746951906706483064527135389268249729198923988269734225555828878127727198309639381409487938852110285656862378927910517352663397639411768717775131296635054859250789751790262892592029253937946263602276676148101668228251994581834504510002903099313220652003937064997619228142987320697789318561042371527760347452,
  653209023513526138862027177738334361151951004856073658610499890754420193948773042939369374561450909023869335300572894769963810285]

private def model_packet2 : ClippedChartReplay 128 117 11 1 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000429/10000000000000:ℚ),(93661/100000000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000027/2500000000000:ℚ),(25193/6250000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996132162929/10000000000000:ℚ),(142503/20000000:ℚ),(1873/2000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000429/10000000000000:ℚ),(25193/6250000:ℚ),(93661/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996132677419/5000000000000:ℚ),(712427/100000000:ℚ),(712427/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998066083669/5000000000000:ℚ),(142503/20000000:ℚ),(201519/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998066083669/5000000000000:ℚ),(201519/50000000:ℚ),(142503/20000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498343085101/500000000000:ℚ),(381769/12500000:ℚ),(402661/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(25193/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966861705697/10000000000000:ℚ),(1726799/100000000:ℚ),(381769/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(500000000101/500000000000:ℚ),(86431/5000000:ℚ),(86431/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(363690787/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(363690787/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(363690787/2000000000000:ℚ)⟩],![⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(363690787/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(363690787/2000000000000:ℚ),(363690787/2000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩],![⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(7829729029/5000000000000:ℚ),(7829729029/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 117 11 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3280929535756538521235601485539073670376295226124612751455324729796182328983685264985606365329633982625193699042406260966451349028897808176532607854951808390802985557995183099106756159221935675830370396174331053005255415938724654529747657784275073 (-1455525090877725246802827/385175000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3280879864258399589031759779302295361780107777524754521435530865839261128576051737381079427015243024485357062002249763148974831227996723613439081973491221162011961508440598023693715156315210234407851054356044411887763992346825402927069205086126211 (-7277515363211076902690181/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281017991135499865989606897844323623348425232252673802302260813172219131582302411549380614127902679685349340508666218688012781752906067519439508138571410763981590423731848318881154813344793325020945296816233621727245038705064893149546694432080132 (-1776811995881974416663/470184326171875000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274112142172203734283216147410357064360994984985539001359828086904474350778015204295950380132154421542943852110463242976437644222696385361230811396480051162972603486118782753084996503855157587793249781251040129425696263348080964511744540046606597 (-1452500672033638311562623/385175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280865147742171277728278531536622384702278081365299706803177681772733118921726588508959365216834492504459176668492784582296794081585983423553508401815310083333936751908544452953703045030555341263090899015782950316657619209068136842652792386044165 (-454842666013548756866169/120367187500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3280717018843421602688083940031025407268869585752510895861620024580624938726003295577340909868547017907466874445730807629687562622040924129583528061306566611790509157383245644275691453491499245381022484407279204820186086406902210526158165159526657 (-1819288503431872428126417/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280063292959685809172482497638803867990674090884157909769345624467327828310005220918913176581162050048491163942804897070356136678797167423596451024376583886677975070460948573086881664791458339001523322690375433274376052209996187724994502912983297 (-454731506000252353629213/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278869379766092304123216633382211656433765237702981155414830411033840199000284033158459304545108635187833169725379957807102911654758532772486895411137375443407437274867706897383470798697048148693954474307481175688394102523664067173090182711296257 (-363652790636779614483201/96293750000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280496974367136970534024773548377229869683721193013470028959347097761084703823212122590898795718897754502097947862867564328262625646986342255582292241074060139068091835187364822925486949775931880607213629552631346899652590636691057642053160059008 (-454791625732207031842779/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279780761895023747814717651071859812354011738676792105187987480208397458375432847619431563742838357016186557082873529532339968175365711340618743776784708104286365568538192230431903827571716552427752268600978392511795070850836272401229801083412608 (-1818769305405174851468181/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280758381370450667850137151315601422054317219875208733839775167478521382343187740445594617908572233883916878201181177708726165200782250031599018025689299762763185785137240129540959099806951766118449085404458112955380178509277462826573086157529216 (-90965573712540641969091/24073437500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269942341021692306669483650526963984711234079671449033777447203606686524894512059139814830030139199038431077494575110591254330253089004380116030888176490107064329653074186654789360157572965370650773912357123287213437468546182818702124932045291784 (-7253254210393364521769271/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280816726496738423942573627749526430999396551256098508213982758121448312266182736813837650041915361184364138727719313856132795456295230141150155431627145966464153630887152629979423886740858573652902075621431870153121311577932732786232395259527432 (-7277375260281443193130251/1925875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279356926227633806912693888893232775052611552728208219533743828378410975161926438435790213825763136080690339136380168783247072381442900760909983675181695588613667935585776728590353749565670773964278572062354441026070015413612149589541529463324802 (-7274137334410932652881771/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278955438827366608241807903708635109007273050914700217247555511107928185369610177710270279461261179334692455568701532750294129941220155207317374476630745305691203688164478686646081942389983150391793397237745065025616714318782544260370513725976706 (-7273246655243977289982531/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267764583136072612565563727054934253961251155060832196654140706968968898405931638892663134646935793975069040850192839083549206892263394920028887850706406621815094390704391688536261526696122437893932460382150698809877005823084844715926048495718530 (-3624211780573551676231011/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275720748560272878313354399853318484595647049221468520884540586192111639959174824219152449365227325361477325121206314524826317817873789688966561457917064140615324209690324825513237265848809390214186198345962926131078832212361330259930401839612034 (-3633035805102923725737261/962937500000000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤117) (j : Fin n) :
    Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough117 : ∀ j : Fin 53,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h117 : j.val<117
  · let offset : Fin 53 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough117 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3280929535756538521235601485539073670376295226124612751455324729796182328983685264985606365329633982625193699042406260966451349028897808176532607854951808390802985557995183099106756159221935675830370396174331053005255415938724654529747657784275073 (-1455525090877725246802827/385175000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3280879864258399589031759779302295361780107777524754521435530865839261128576051737381079427015243024485357062002249763148974831227996723613439081973491221162011961508440598023693715156315210234407851054356044411887763992346825402927069205086126211 (-7277515363211076902690181/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3281017991135499865989606897844323623348425232252673802302260813172219131582302411549380614127902679685349340508666218688012781752906067519439508138571410763981590423731848318881154813344793325020945296816233621727245038705064893149546694432080132 (-1776811995881974416663/470184326171875000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3274112142172203734283216147410357064360994984985539001359828086904474350778015204295950380132154421542943852110463242976437644222696385361230811396480051162972603486118782753084996503855157587793249781251040129425696263348080964511744540046606597 (-1452500672033638311562623/385175000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280865147742171277728278531536622384702278081365299706803177681772733118921726588508959365216834492504459176668492784582296794081585983423553508401815310083333936751908544452953703045030555341263090899015782950316657619209068136842652792386044165 (-454842666013548756866169/120367187500000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3280717018843421602688083940031025407268869585752510895861620024580624938726003295577340909868547017907466874445730807629687562622040924129583528061306566611790509157383245644275691453491499245381022484407279204820186086406902210526158165159526657 (-1819288503431872428126417/481468750000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280063292959685809172482497638803867990674090884157909769345624467327828310005220918913176581162050048491163942804897070356136678797167423596451024376583886677975070460948573086881664791458339001523322690375433274376052209996187724994502912983297 (-454731506000252353629213/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278869379766092304123216633382211656433765237702981155414830411033840199000284033158459304545108635187833169725379957807102911654758532772486895411137375443407437274867706897383470798697048148693954474307481175688394102523664067173090182711296257 (-363652790636779614483201/96293750000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280496974367136970534024773548377229869683721193013470028959347097761084703823212122590898795718897754502097947862867564328262625646986342255582292241074060139068091835187364822925486949775931880607213629552631346899652590636691057642053160059008 (-454791625732207031842779/120367187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279780761895023747814717651071859812354011738676792105187987480208397458375432847619431563742838357016186557082873529532339968175365711340618743776784708104286365568538192230431903827571716552427752268600978392511795070850836272401229801083412608 (-1818769305405174851468181/481468750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280758381370450667850137151315601422054317219875208733839775167478521382343187740445594617908572233883916878201181177708726165200782250031599018025689299762763185785137240129540959099806951766118449085404458112955380178509277462826573086157529216 (-90965573712540641969091/24073437500000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3269942341021692306669483650526963984711234079671449033777447203606686524894512059139814830030139199038431077494575110591254330253089004380116030888176490107064329653074186654789360157572965370650773912357123287213437468546182818702124932045291784 (-7253254210393364521769271/1925875000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 117 11 1 :=
  .split 1 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 117 11 1 :=
  .leaf (decodeClippedLeaf 16 3280816726496738423942573627749526430999396551256098508213982758121448312266182736813837650041915361184364138727719313856132795456295230141150155431627145966464153630887152629979423886740858573652902075621431870153121311577932732786232395259527432 (-7277375260281443193130251/1925875000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 117 11 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3279356926227633806912693888893232775052611552728208219533743828378410975161926438435790213825763136080690339136380168783247072381442900760909983675181695588613667935585776728590353749565670773964278572062354441026070015413612149589541529463324802 (-7274137334410932652881771/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278955438827366608241807903708635109007273050914700217247555511107928185369610177710270279461261179334692455568701532750294129941220155207317374476630745305691203688164478686646081942389983150391793397237745065025616714318782544260370513725976706 (-7273246655243977289982531/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3267764583136072612565563727054934253961251155060832196654140706968968898405931638892663134646935793975069040850192839083549206892263394920028887850706406621815094390704391688536261526696122437893932460382150698809877005823084844715926048495718530 (-3624211780573551676231011/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275720748560272878313354399853318484595647049221468520884540586192111639959174824219152449365227325361477325121206314524826317817873789688966561457917064140615324209690324825513237265848809390214186198345962926131078832212361330259930401839612034 (-3633035805102923725737261/962937500000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 117 11 1 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree14_packet1 from rfl]
  exact packedTree14OK_packet1

private theorem numeric310Signed330BoxG16S1Grouped4Support16 (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed330BoxG16S1Grouped4Support16 (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S1Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[876794082698544619850814075212105987719460433656638167786449079158235297483259879911322557940690718448879161515282953631729539318624563570500069042265528693813977304597219412802667374580111947036952054062602592719550623434687387047930614942912796832363626186967031565133377280197540964446048215823722897676891540897271338397583025537607823790010430188013023114804204258156956393063417235104938874687982976483217500,
  960343400362069640616134344158939633790325519375765476087890408478058023037673839427885336990016593441332760559754767788914734170283677158493722257315077391332631059038950402904724074407236686733852596001360491371143864887862267004124103502676146718987529180312472182567460993671006442451843117893226606186821918858063879383428641343887130308953474544061998335381655509442890441459338410880710588571059803622172676,
  871408002947180333828843003363555896448263565041078243651296937247116003165316443292459403993781967807042517364580545278799157358409373667672321551077283479440162222074056039355923853757967911927663920036614998040860079426618584258026718664745117781719461057421310938088900968125322955927540157218684955904263568977773519849132119590026032928013163286477504552725650022072814693097776722178967106600141101266742541,
  864925163991889596415273086039806239608450510576285709656818962521307232387351295403132070248925110555940870491194358983616215961914590623171749531261556648834206698361078646472719547736017425170095889899908485394866347666892124592550847426520385125179395186667070075988154156572244031114435661569780488945546988696154237152285736534844043865983898380108591679841997552411041026561269720491115711972425571015844628,
  366759006592859747357089922275002437739379759007560831330294087963925200910800225991314801260920024798316266057601322965845551610048244320178186818498139719255944817272558237507379944719525393503261095130329762082474253649641979234281886985338254635813861805276207471261574332251648877336442240417873018970255375064197481062036665918526477723282195242709698604716589203942963891884180835027433573146822850223934121,
  862563939305501422694583746997262274534522436677112134101326336923078878372383602507047772190522986185680989330905143618299992481903232636388053477006889872177346281426365903431118625520727031085972452174285649130611257598343084668496087273116161931445141757713316678532825885412021494309699867740676252884269537225828425218962864815630169261644985635465859013757313556558259461711602300621716746922803229719783304,
  930202416712843215412318590378659424455243374722880729630398238564175108336174862208151627026259976662607037296840745581462760267771391517200376427874537254850126635680180358780326344018433066639726486135185765748213189706526426744351184481052185289929816836976908888550412114082191893284141441067448586326588582825904437953889556763198235679433278646138195008651750745514332654134585103812965353544484360526997031,
  981252153625782325407790707990322744115712858417925794956920035994563790740932147983163491426175897721937687808197426367655046826861673265016491467208341351572833452381756563454487534583323565889035937964900031997476802059884944381236592186063052508969614659542943032510751295507357871405324365495328905075527071561468760662236615848913385095107362344946608315231735536794477341741931379349604833445125709727938534,
  931431297492833363771616990610060908103563051762248938540446749775782990845402879955909822297876343198183048533531753497296697319051040878534415986440451742309876117167155206443670360886236796351380551163918426429993029072270157016439780187010285180650824502949160993193729277961984603142191840564457805400393329157955266581873528990137821340341865369403666301539541885205694768633862108509999701276219328429588105,
  795131160281926245028214064518972120273441561026958039195186067865949043969481524810480035656893220580992689866419803889508630236950842594550594882818434258210086474777192445324870812173138964660572655833295856616389832396118738157744087496777032120504581791503361652151349956475891659437188760591440141442209658740740031234919645085596]

private def model_packet0 : ClippedChartReplay 128 157 16 1 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(77207/100000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(173501/50000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996627568803/10000000000000:ℚ),(154199/25000000:ℚ),(69393/20000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996627568803/10000000000000:ℚ),(154199/25000000:ℚ),(38599/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(173501/50000000:ℚ),(77207/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498313970313/2500000000000:ℚ),(154183/25000000:ℚ),(154183/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(77207/100000000:ℚ),(77207/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4997294231251/5000000000000:ℚ),(154183/25000000:ℚ),(403519/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9996627568803/10000000000000:ℚ),(154199/25000000:ℚ),(1717/10000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499063108329/2500000000000:ℚ),(616789/100000000:ℚ),(137227/100000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9990591776617/10000000000000:ℚ),(616563/100000000:ℚ),(165989/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996627568803/10000000000000:ℚ),(69393/20000000:ℚ),(154199/25000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(2761817/100000000:ℚ),(86669/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(173501/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9969814811109/10000000000000:ℚ),(1552957/100000000:ℚ),(2761817/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011109/10000000000000:ℚ),(1554409/100000000:ℚ),(1554409/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(2763146977/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩,⟨(2763146977/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(170041923/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(170041923/10000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(170041923/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(170041923/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(2763146977/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩,⟨(2763146977/5000000000000:ℚ),(2763146977/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 157 16 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3390084098520977717919338662345894951956626581385799080196188539344216185143429198277954022489365843457003991658370448703775753055330130235992040978782751143846593342594342419541234214873220012205914801655190262980635803064525483663104591523504257 (-5114033684668269625696917/1309750000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3390157915524504006947493420911060747924044030616816248625981496656006344644169888275302974758600790864131683365399922911240430126291683251333547041891641569334603652225084122650326471550212399438469395585632810716852001176377677404588524756046082 (-5114144897912305153978083/1309750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3390043517401890457629149341005200859058248353202713373076450388945618452754828182663627655897428618874523852408075338733554413778764815427541528362713481799308761192468225656066828310716184426074883951322488769263153463090857208601307083239587971 (-2556986232471082983769317/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389742883719920136390038495837812680037543981124302716780312234721475374528033241252068433427212121133387961057850314063386806168676441569853522893067162741820657180021263027215344958677403529097301585358277957678718862545680939729055023118209155 (-2556759450159950930868183/654875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389746556337244774763100944840441313474537844797625288668096071660346319963327875784905626261100855579266697619174560227306575737344314554558064150611314786682943714715551310423841030984962091516124893362727195097652421305786361701719547137790213 (-1278381147765033077859081/327437500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3390134707708646016812657100905393012915951343524488094216917778788991522526871237832294863328917011977370651982392016890307300023145912046392785899603143036928185589663596513127221041209384551906722817823155966711275160635916037254941209358274823 (-2045643962754776139237663/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390177294441450042332587063787603726378848592274510178242771417168682788978930978156588060671010430066229612232611501401829388650460784431499464422971660768241013934285437378450881330752699669017249828756654485159855512588358996069724712196673799 (-10228348230474546096698457/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385982227767501247383545388550472053008357674270581760782323398060296557125101168585176439350718473534483634274286053212977385915031272499043157900143506541370607311136296302792627541276575815059832362840095748135149593224127443401538906743410951 (-2553922981257549774203307/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389722801535827619279812869737070347570066122687639040107822328053148916658118978819023671338887218896650313239097823057444377728761662399507140037063220402469502034166697850897836176659697745063305442566675554688775986000429336855831152563191938 (-10226977176960747590144649/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3390047137925351790691506951366256889638399718647248951285311877775067219663939888871698558479013627080179622140288474211652258911118300797038566786168930081566369518672713444429228215395404449150375316822187377194450039316855047092145211506987269 (-2556988948807507420387521/654875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3381701206220004283361443012521479871169528191960416397710674445310209990342301813527872631537514076025991733177394129452838256580386923290835195485198754351250657087507523084594646351918992972721992601806140354015790808975164436433759356254458114 (-5101387971454777809855351/1309750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3390105821661747509476734545960133758791360428269171640573283390165086169945264197892099074010681041570073737186165081286488792175097389400606490443104681595284901004243461002652246937087466353527476327341051789009895401322827213074440586316779777 (-10228132699132468368180213/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389766325958160945795407282309019498981411171836244098085673533645553834879976209220953716928094491678776982780815371649234724784645152799117232383417043741471047959940930857722140456354834649175234790961561766622662734277741603156125527997976833 (-10227108444814498652125953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388877031627037987278321964655510537901271437753711618101556803679488460911930465020014762351274252471971329001723432112471678423691213192487955455532319706430006844541830059972928978713191555620705581519861165450930105771351425514680126248096001 (-1022442550323373613745213/261950000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389957927185380215295446628934752204545650285022683928850350538903086615662258907047519002339738428033751309899246664369139481989596792954683151242476925152624235423395834431468217747128043965491026546642278184723736686969273038006145660327923840 (-10227686428737170394274047/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389812976012259894938190067719867184608046492219392221333497331145305833421322356924925961880269726818699710721768013146870570704129302175267706539530642206741330758534701253256807827844085052977857999645899692170431803556340342280134981168287872 (-10227249102508625606728083/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388592026103895145769709057007281690626087260492750488683159649246259075553196655963710439030156210120337535676300732137042980803669885975166178384652155976213474995004650800796122170232289115991076655651367984818271839998178556256665946315157632 (-10223565513259135575625953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388369324840609829335906294735440894827264398348243824613855349682499651618621251936480550240892633480927833532733803386883595503760688618518042007434971425424395378857338481070768687375377276026646299696834525790582485969324198342989953485967488 (-10222893577664464362874047/2619500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3377950396007646387928355441465377809096742098416932854113236711852183437205508887699655209486120580815471689330046009257388950275270108008420792995934315288872605716389538295963043435201243419201058775369514352774728374184798374149896431296352525 (-5095729533587789680549047/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389443187727479748473525767241376276940697665040205883616984125375100556525236169045338337684342401470696897922803246611145335490120808385288410135431188095063041195964972384401370638917815382679157121261639968223461269345808219050420776671678733 (-10226133644347158914125953/2619500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388735622836584436660646434432527906327128963413905184640035612112339649179222381568224284510818172297555773990198841263605508697073941852943653709590958604283095480322815119483336715912896877794662114187265450817250045607319147213438178178211970 (-10223998843577818047928083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388434155652810413908860729143197131436192362485187799149969599889904652340495978413781173175926717819244067225186400970098478288268687420871638662980334130634748446527365975336296516753909903409918932140132973531585229396907294808096811774541954 (-10223089197610633476827859/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376079991912292246916177319098494381799149403404906170148353042189463220732138801351797466013661955576268419957292911676735184115921035607795320147416063156219386688131992214304928641041718884957298492620845797070279918990443684406222146556027010 (-10185816164771376018925953/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385470744176022958603174813009430249274532396747813228789148742300015107728599478791540348835411543671775566512940818262910073112447389715152282039820234809505849690450405705314695594897783192596795942238410749813562393594986298528218713033515138 (-10214148520077368810622141/2619500000000000000000000:ℚ) true)))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤157) (j : Fin n) :
    Fin 157 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough157 : ∀ j : Fin 29,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h157 : j.val<157
  · let offset : Fin 29 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough157 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3390084098520977717919338662345894951956626581385799080196188539344216185143429198277954022489365843457003991658370448703775753055330130235992040978782751143846593342594342419541234214873220012205914801655190262980635803064525483663104591523504257 (-5114033684668269625696917/1309750000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3390157915524504006947493420911060747924044030616816248625981496656006344644169888275302974758600790864131683365399922911240430126291683251333547041891641569334603652225084122650326471550212399438469395585632810716852001176377677404588524756046082 (-5114144897912305153978083/1309750000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 157 16 1 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3390043517401890457629149341005200859058248353202713373076450388945618452754828182663627655897428618874523852408075338733554413778764815427541528362713481799308761192468225656066828310716184426074883951322488769263153463090857208601307083239587971 (-2556986232471082983769317/654875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389742883719920136390038495837812680037543981124302716780312234721475374528033241252068433427212121133387961057850314063386806168676441569853522893067162741820657180021263027215344958677403529097301585358277957678718862545680939729055023118209155 (-2556759450159950930868183/654875000000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3389746556337244774763100944840441313474537844797625288668096071660346319963327875784905626261100855579266697619174560227306575737344314554558064150611314786682943714715551310423841030984962091516124893362727195097652421305786361701719547137790213 (-1278381147765033077859081/327437500000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 157 16 1 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3390134707708646016812657100905393012915951343524488094216917778788991522526871237832294863328917011977370651982392016890307300023145912046392785899603143036928185589663596513127221041209384551906722817823155966711275160635916037254941209358274823 (-2045643962754776139237663/523900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390177294441450042332587063787603726378848592274510178242771417168682788978930978156588060671010430066229612232611501401829388650460784431499464422971660768241013934285437378450881330752699669017249828756654485159855512588358996069724712196673799 (-10228348230474546096698457/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385982227767501247383545388550472053008357674270581760782323398060296557125101168585176439350718473534483634274286053212977385915031272499043157900143506541370607311136296302792627541276575815059832362840095748135149593224127443401538906743410951 (-2553922981257549774203307/654875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389722801535827619279812869737070347570066122687639040107822328053148916658118978819023671338887218896650313239097823057444377728761662399507140037063220402469502034166697850897836176659697745063305442566675554688775986000429336855831152563191938 (-10226977176960747590144649/2619500000000000000000000:ℚ) true))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 157 16 1 :=
  .split 1 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3390047137925351790691506951366256889638399718647248951285311877775067219663939888871698558479013627080179622140288474211652258911118300797038566786168930081566369518672713444429228215395404449150375316822187377194450039316855047092145211506987269 (-2556988948807507420387521/654875000000000000000000:ℚ) true)

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 157 16 1 :=
  .split 2 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 157 16 1 :=
  .split 0 true packedTree2_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3381701206220004283361443012521479871169528191960416397710674445310209990342301813527872631537514076025991733177394129452838256580386923290835195485198754351250657087507523084594646351918992972721992601806140354015790808975164436433759356254458114 (-5101387971454777809855351/1309750000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 157 16 1 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private def packedTree11_packet0 : ClippedChartTree 157 16 1 :=
  .split 2 false packedTree1_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 157 16 1 :=
  .split 0 false packedTree0_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3390105821661747509476734545960133758791360428269171640573283390165086169945264197892099074010681041570073737186165081286488792175097389400606490443104681595284901004243461002652246937087466353527476327341051789009895401322827213074440586316779777 (-10228132699132468368180213/2619500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 157 16 1 :=
  .split 1 false packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15 : ClippedChartTree 157 16 1 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3389766325958160945795407282309019498981411171836244098085673533645553834879976209220953716928094491678776982780815371649234724784645152799117232383417043741471047959940930857722140456354834649175234790961561766622662734277741603156125527997976833 (-10227108444814498652125953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388877031627037987278321964655510537901271437753711618101556803679488460911930465020014762351274252471971329001723432112471678423691213192487955455532319706430006844541830059972928978713191555620705581519861165450930105771351425514680126248096001 (-1022442550323373613745213/261950000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 157 16 1 :=
  .split 2 false packedTree14_packet0 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 157 16 1 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389957927185380215295446628934752204545650285022683928850350538903086615662258907047519002339738428033751309899246664369139481989596792954683151242476925152624235423395834431468217747128043965491026546642278184723736686969273038006145660327923840 (-10227686428737170394274047/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389812976012259894938190067719867184608046492219392221333497331145305833421322356924925961880269726818699710721768013146870570704129302175267706539530642206741330758534701253256807827844085052977857999645899692170431803556340342280134981168287872 (-10227249102508625606728083/2619500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388592026103895145769709057007281690626087260492750488683159649246259075553196655963710439030156210120337535676300732137042980803669885975166178384652155976213474995004650800796122170232289115991076655651367984818271839998178556256665946315157632 (-10223565513259135575625953/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388369324840609829335906294735440894827264398348243824613855349682499651618621251936480550240892633480927833532733803386883595503760688618518042007434971425424395378857338481070768687375377276026646299696834525790582485969324198342989953485967488 (-10222893577664464362874047/2619500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 157 16 1 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3377950396007646387928355441465377809096742098416932854113236711852183437205508887699655209486120580815471689330046009257388950275270108008420792995934315288872605716389538295963043435201243419201058775369514352774728374184798374149896431296352525 (-5095729533587789680549047/1309750000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 157 16 1 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 157 16 1 :=
  .leaf (decodeClippedLeaf 16 3389443187727479748473525767241376276940697665040205883616984125375100556525236169045338337684342401470696897922803246611145335490120808385288410135431188095063041195964972384401370638917815382679157121261639968223461269345808219050420776671678733 (-10226133644347158914125953/2619500000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 157 16 1 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 157 16 1 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388735622836584436660646434432527906327128963413905184640035612112339649179222381568224284510818172297555773990198841263605508697073941852943653709590958604283095480322815119483336715912896877794662114187265450817250045607319147213438178178211970 (-10223998843577818047928083/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388434155652810413908860729143197131436192362485187799149969599889904652340495978413781173175926717819244067225186400970098478288268687420871638662980334130634748446527365975336296516753909903409918932140132973531585229396907294808096811774541954 (-10223089197610633476827859/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3376079991912292246916177319098494381799149403404906170148353042189463220732138801351797466013661955576268419957292911676735184115921035607795320147416063156219386688131992214304928641041718884957298492620845797070279918990443684406222146556027010 (-10185816164771376018925953/2619500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385470744176022958603174813009430249274532396747813228789148742300015107728599478791540348835411543671775566512940818262910073112447389715152282039820234809505849690450405705314695594897783192596795942238410749813562393594986298528218713033515138 (-10214148520077368810622141/2619500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 157 16 1 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree24 from rfl]
  exact packedTree24OK

private theorem numeric310Signed330BoxG16S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed330BoxG16S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S11Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP1021D320N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228386006813, 10228386006816), (10458381648110, 10458381648113), (10689973621593, 10689973621596),
  (10923148932497, 10923148932500), (11157894882052, 11157894882055), (11394199056530, 11394199056533), (11632049316849, 11632049316852),
  (11871433788708, 11871433788711), (12112340853197, 12112340853200), (12354759137871, 12354759137874), (12598677508251, 12598677508254),
  (12844085059728, 12844085059731), (13090971109845, 13090971109848), (13339325190939, 13339325190942), (13589137043111, 13589137043114),
  (13840396607520, 13840396607523), (14093094019970, 14093094019973), (14347219604780, 14347219604783), (14602763868919, 14602763868922),
  (14859717496396, 14859717496399), (15118071342879, 15118071342882), (15377816430548, 15377816430551), (15638943943155, 15638943943158),
  (15901445221287, 15901445221290), (16165311757822, 16165311757825), (16430535193566, 16430535193569), (16697107313057, 16697107313060),
  (16965020040542, 16965020040545), (17234265436102, 17234265436105), (17504835691928, 17504835691931), (17776723128738, 17776723128741),
  (18049920192325, 18049920192328), (18324419450240, 18324419450243), (18600213588584, 18600213588587), (18877295408930, 18877295408933),
  (19155657825348, 19155657825351), (19435293861535, 19435293861538), (19716196648048, 19716196648051), (19998359419635, 19998359419638),
  (20281775512655, 20281775512658), (20566438362586, 20566438362589), (20852341501621, 20852341501624), (21139478556342, 21139478556345),
  (21427843245469, 21427843245472), (21717429377686, 21717429377689), (22008230849540, 22008230849543), (22300241643401, 22300241643404),
  (22593455825494, 22593455825497), (22887867543989, 22887867543992), (23183471027155, 23183471027158), (23480260581566, 23480260581569),
  (23778230590368, 23778230590371), (24077375511596, 24077375511599), (24377689876540, 24377689876543), (24679168288169, 24679168288172),
  (24981805419591, 24981805419594), (25285596012562, 25285596012565), (25590534876046, 25590534876049), (25896616884808, 25896616884811),
  (26203836978048, 26203836978051), (26512190158081, 26512190158084), (26821671489049, 26821671489052), (27132276095670, 27132276095673),
  (27443999162023, 27443999162026)
]

private def supportGrid310SharedP1021D320N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP1021D320N64[i.val]!⟩

private theorem supportGridValid310SharedP1021D320N64 : supportGrid310SharedP1021D320N64.Valid (1021/701:ℚ) (1021/701:ℚ) := by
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

private def model_packet1 : ClippedChartReplay 64 78 5 1 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP1021D320N64 (by decide) (1021/701:ℚ) 1232854429970144255733945182987310266542439395268113778695472549176361869625596615173321885699543925867722261592986492547041209128106849311171813010601287000261667842330230959620753832087298478501084914090980860273650883495524632245713348961972803749679479968785651757866662944811160427792705530516274645735410355539447690515563265972574786128289762272805636660366091110775684130736407353988853433049661329842583998702214296036910612651997874112501588613578926763419979550099307488227211070499571764313953377257858422722591071673900065692403716150717681312717554830207699418222175454536197651781964694261433745871674291000273142804447165212980763652524117084519698681043964774782766176857888505022939409346493832874892433719496810717743893876353859144157622248925102258378741449528032155928782826081171627276729333087804492482186995426922850484634039273984118733754946983462543279275479145546180919132183468034087448448722660728935764519722232162146732177297372989735077585194546122188113690996007513509107385328845170555477610962328663672651221207563451514859348375977128844042306207065913934767733242086734301164003864820146025266978393429060947692158847570481427155294573828212216396092868772178493174878649470391870457843208833229874828401851377076521810735208619536654677679671901279817716530642561870504497235064492930267366428945862357073049322456147789524504823547862048379730328491063829893924974811195764385291821601473818628642148537699999622573926039958799092124285272599277508718121563656182106852177138047258647458943823520815353589555831242066521950532920914325272404650179357433836185927546374465800323380912404252805587394195472722062306565969676435744913310511127563921204808732239516635788741668425720087270290351555191354404652352913759176826151313663688131490821138103429217603278169534971958798759988313011828335528341781396680997837538275209515764766475358657764256116265401253249238802476619646529362067663341605170341971964182322933780591377228017506759100384607842604902189747386967024370867120 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(13271/4000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49853251571/50000000000:ℚ),(10719/400000:ℚ),(165737/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(13271/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985325161271/5000000000000:ℚ),(300881/20000000:ℚ),(10719/400000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011329/10000000000000:ℚ),(752881/50000000:ℚ),(752881/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 78 5 1 :=
  .split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3421859088719640657403090980280654518893369245001190824157691579769621424995424847164750452261426645653529384472538182515934504048624173954547031345538030734279919538357816051717034014843595566845324308309636102829864219061583712330124049586589952 (-1038502251832561892061219/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420985813251315741276679611724560153099991259546544600715511225154402497406297050152605559929552401546370090900391673144783233130832616677319095878431521704844843563164439387903590324298184938307039238139278654930869220826977462064036242313187584 (-1038237222734327534661219/263500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420630507060382685380150288585738299817969521768554293142689036543092114406919059593332547033901489041936036867510438235543157564242818625525744864040013274428402622175890427916212837541652306185354518725484507624638694836044173291314548124160256 (-1038129392912000861171019/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3419873192530554875640317775587578469824586119986293601974650045540389097098508335061765902088113820060653786141698121314464247202661843591962177539149029043804227659042010995592064587461452379779668459178212894559288133376693094724497813380272384 (-5189497777451027030799/1317500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3420843076067362381592981126048919902678464419176339471695211766404330265475921949973604405421764364888700661254538367120988394501087109248382694518787881919111787531846053783580272356676290719218434409809043095883230908141325058808908290664489088 (-5190969409135521528201/1317500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3420617457547761961982789772068902777671794632437433445893882336158803435175979814547248326524106089370907510141481586686891968854047892657859472143500398941680523548640276241183649809257735797039698331297540461927903628060046876815946165626081537 (-1038125461602220374930819/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421687152925612069302754247830653894300818359642269287999682026596398327203678318763959953818008060076731043390686122515620909348247160573456303950057616304416622324596654744428289893524538641540023093601434895073668961477245699825199588632719488 (-5192250393700890168549/1317500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3408974713643983025517449515463718429849371046322701886893611604838059219332815706471022671674169153719052404787472936887029785032685271074730890771580206633116585761552635849863799589396365960493009310798693849022394529812852374661639807651549442 (-517295985404627635274349/131750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420254102855032677574982469504247880385709233394663789382750531383199511029176261663040835686317552490086101535061915668159021923760329619468490671341602124058932582607734097495507029292766448168859553619942247395071948334406309558022342970183938 (-1038015138513433216198647/263500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3421955175849495838864096660066182934550282222935684551465588479863728732947763464141431042688878271153758447926120165228731286926381294858990484661327275466251376599483885390851606355010978899316918357633293900820605415669671646670501942680576130 (-1038531427476727840200051/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3415485821362239157472387217834620856296062389998064069613771505463987796246922587016969560729830218029600422062720233698204184227655311073674656400176388215324620525905857843754519551488684464093557832995788795213851405464677130042036288141459586 (-259142007761739737400651/65875000000000000000000:ℚ) true)))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (51/16:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤78) (j : Fin n) :
    Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP1021D320N64 (1021/701:ℚ) := by
  decide +kernel

private theorem supportThrough78 : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP1021D320N64 (1021/701:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP1021D320N64 (1021/701:ℚ) := by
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
  by_cases h78 : j.val<78
  · let offset : Fin 14 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough78 offset
    rwa [atIndex] at valid
  omega

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Signed330BoxG16S14 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(1021/320 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (51/16:ℚ) (1021/320:ℚ) (1021/701:ℚ) supportGrid310SharedP1021D320N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP1021D320N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed330BoxG16S14 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(1021/320 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Signed330BoxG16S14 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/8:ℚ),(41/50:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (3/4:ℚ) 2 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (3/4:ℚ) 2 2 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1740731983/1540700000:ℚ):ℝ) ((18513794583/7703500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(1021/320 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((60969263/52700000:ℚ):ℝ) ((613807863/263500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (41/50 : ℝ)*X 2 2+(3/4 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S1Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S11Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed330BoxG16S14⟩

#print axioms solution
