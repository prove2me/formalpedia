-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:27:04.944492+00:00
-- url     : https://prove2.me/submissions/bd6fafec-a490-495a-a135-2f4dbad5daa9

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








end HlawkaSchatten.DiagonalCutoff6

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51001D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114041255628, 10114041255631), (10228487352632, 10228487352635), (10343336597414, 10343336597417),
  (10458587316359, 10458587316362), (10574237855451, 10574237855454), (10690286579891, 10690286579894), (10806731873738, 10806731873741),
  (10923572139551, 10923572139554), (11040805798043, 11040805798046), (11158431287740, 11158431287743), (11276447064658, 11276447064661),
  (11394851601979, 11394851601982), (11513643389737, 11513643389740), (11632820934520, 11632820934523), (11752382759165, 11752382759168),
  (11872327402475, 11872327402478), (11992653418933, 11992653418936), (12113359378427, 12113359378430), (12234443865983, 12234443865986),
  (12355905481502, 12355905481505), (12477742839503, 12477742839506), (12599954568874, 12599954568877), (12722539312627, 12722539312630),
  (12845495727663, 12845495727666), (12968822484533, 12968822484536), (13092518267218, 13092518267221), (13216581772903, 13216581772906),
  (13341011711760, 13341011711763), (13465806806736, 13465806806739), (13590965793348, 13590965793351), (13716487419479, 13716487419482),
  (13842370445177, 13842370445180), (13968613642467, 13968613642470), (14095215795158, 14095215795161), (14222175698658, 14222175698661),
  (14349492159792, 14349492159795), (14477163996630, 14477163996633), (14605190038305, 14605190038308), (14733569124850, 14733569124853),
  (14862300107029, 14862300107032), (14991381846175, 14991381846178), (15120813214031, 15120813214034), (15250593092593, 15250593092596),
  (15380720373958, 15380720373961), (15511193960175, 15511193960178), (15642012763098, 15642012763101), (15773175704243, 15773175704246),
  (15904681714645, 15904681714648), (16036529734724, 16036529734727), (16168718714148, 16168718714151), (16301247611700, 16301247611703),
  (16434115395151, 16434115395154), (16567321041129, 16567321041132), (16700863534998, 16700863535001), (16834741870735, 16834741870738),
  (16968955050806, 16968955050809), (17103502086057, 17103502086060), (17238381995590, 17238381995593), (17373593806655, 17373593806658),
  (17509136554538, 17509136554541), (17645009282451, 17645009282454), (17781211041427, 17781211041430), (17917740890214, 17917740890217),
  (18054597895173, 18054597895176), (18191781130175, 18191781130178), (18329289676506, 18329289676509), (18467122622765, 18467122622768),
  (18605279064772, 18605279064775), (18743758105472, 18743758105475), (18882558854845, 18882558854848), (19021680429813, 19021680429816),
  (19161121954154, 19161121954157), (19300882558412, 19300882558415), (19440961379813, 19440961379816), (19581357562181, 19581357562184),
  (19722070255854, 19722070255857), (19863098617604, 19863098617607), (20004441810555, 20004441810558), (20146099004108, 20146099004111),
  (20288069373861, 20288069373864), (20430352101533, 20430352101536), (20572946374891, 20572946374894), (20715851387677, 20715851387680),
  (20859066339533, 20859066339536), (21002590435933, 21002590435936), (21146422888114, 21146422888117), (21290562913003, 21290562913006),
  (21435009733155, 21435009733158), (21579762576683, 21579762576686), (21724820677194, 21724820677197), (21870183273724, 21870183273727),
  (22015849610678, 22015849610681), (22161818937763, 22161818937766), (22308090509931, 22308090509934), (22454663587318, 22454663587321),
  (22601537435182, 22601537435185), (22748711323850, 22748711323853), (22896184528654, 22896184528657), (23043956329881, 23043956329884),
  (23192026012714, 23192026012717), (23340392867177, 23340392867180), (23489056188085, 23489056188088), (23638015274986, 23638015274989),
  (23787269432110, 23787269432113), (23936817968321, 23936817968324), (24086660197064, 24086660197067), (24236795436314, 24236795436317),
  (24387223008528, 24387223008531), (24537942240598, 24537942240601), (24688952463802, 24688952463805), (24840253013757, 24840253013760),
  (24991843230372, 24991843230375), (25143722457806, 25143722457809), (25295890044419, 25295890044422), (25448345342730, 25448345342733),
  (25601087709371, 25601087709374), (25754116505050, 25754116505053), (25907431094502, 25907431094505), (26061030846449, 26061030846452),
  (26214915133563, 26214915133566), (26369083332420, 26369083332423), (26523534823464, 26523534823467), (26678268990965, 26678268990968),
  (26833285222982, 26833285222985), (26988582911323, 26988582911326), (27144161451509, 27144161451512), (27300020242737, 27300020242740),
  (27456158687841, 27456158687844)
]

private def supportGrid310SharedP51001D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP51001D16000N128[i.val]!⟩

private theorem supportGridValid310SharedP51001D16000N128 : supportGrid310SharedP51001D16000N128.Valid (51001/35001:ℚ) (51001/35001:ℚ) := by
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

private def supportWords : Array ℕ := #[434139126633207479715869406568876619318557341245662918356772459984553193279825407616443714718758969278871650779119328951005505935927128044954250971261834719282221161557830192274198429952947552724631853557967752911317911224362597493928337730445945832640367225947372637401707125560142413782418420210894507384612984737861105653298918981403579714239651035641940068557299348178979695426204960121995009415580021078080652,
  807596933911236432212021514970929651860367938234516386708837237178187308332982397563066317231580419586510980161295427096445263253347130646746006920453727288448463285980416277555644852252279401383596514583672805550542437492089181184443344781293832585470372009064280680776100721580337547724598613697155268205929387791339330974512850049792676279128861928020540462536730986593036733062380684052611417136761543977839223,
  969233923604762504947719951801322141269349161216176316160261547720438254047938776775127711574207530742420899427075699053546290025346133683661576393597934309609938840658469012631470370186368209773081898897876595704597524832607166052674351806800204146879974016446850012914982693041260144443425098772640083201281735522176834286810795263610449199565502518102356663490256755275516738673237449692554103703572552051567457,
  934637706857848124127815056051008787551427645912664223301231484305761481957227994028210224491167120894805268562916547577024220030386412316351514431874664963768772034834883104089293766163060041025500575387979070765351931496899285218333192539257031620243430847089647888633961201025657647817642305384752310046702714345086306795824522427889439048748532309981851362521903737868456192279394884087441371263927710506852729,
  1039668542077002364783799012550570546150487105378501546081911453191827530975693420014499209776381322781258125334893306553481327320680570063276830269893160528696809379848044737132393550170335145270787367885916308015036726111997865653805087803216879428873101105971723849124422429554668272976033534147020430230967443039393003213344412011807540198216060889294780843389833789925844542170758159254883302443093380350798169,
  757779939971259989809737650388047634080998935038725431538671566441868779498240895903607816904495070867907261859577439746790406217590143978025188040360645627758663415292621749529115716733225724487535462917136715378196215904581284427824101492458548140765889387438194929010413376032686209581056886119024668325834737381047869336165338809787595327828589127831883260194287740195472828225548217821701060571314310137678349,
  774910391931060736943314662785160359025830702860804422996914140234995413553721873645310509523288440164095854985167305677060725153585344317349782509550255026702556440791368705980488271639148693599640126523144669989634061835772334447088965166182487593361812825661816302115996820662418751738224574187704978414527787251598018717870684511503758373047778150975765029820513909181570488410623696131738874675085519062731560,
  530036639923983334459513555128706145890510750223767255020761865399743153823411504397634692188571433466475509310825905966687998243172600630018459771225460452273398756764668089505457249799245789968984328721935261044053687688647467137415883843733717241720479918392197225320304831011081131668362463356523598997587427623118009206820903183668537056033804420896256067965183833012153177784909209764837785631493382006480409,
  1160742902312476793892458069154910516210856956491498247643174596075273453669316654850148965090593194942006245856207001491350354631792159268377763803918532356375707752431092554415207753545035916290277918486185363342711697770977132409729078091774588463916297665799934446565908036843168944271405397624867454494431559068042125289778349997305108133891275769088790416647566059290716178641269021044271629108501170951986598,
  906046828878253549460108591187876947679617735458011653922756450885231152072087590249413269740107707074516230479837472400050246003540304411479555641441331437844361289214190564766551604880062968596291085472976780101113004289193031190038771671190515314688089437303341610323607015884487816487125260805778639672397189585760283751576052774202066348422146409290751678614665268635914087739575171676071048667134428426457337,
  832184349035360377617385933668906948858895402520984102814580463632356956157988739074824438430260486807017606626569137997056816306659364979736531536699316722391785792120716881006709690332277960943361009440831646509877709936361305607916567201260461776350328951313546291549672765141949192451149602142401259138192747022764850018732811848829185504607263032061582288228493767504093280893733813024492355029902384956785897,
  874399602544503978704774953875142307516700414545496687576679070994867579204928210870221896506759735959756875331953713666791455287486093058236351488211265376112451072583945629469911988842575439987258180484600841157711343549043309003692508456115471941838979171514192511740750695841292890697379568496487155593404438368216182722050237542244500056804605564329009788017934498693210599320176612134384895926273312393585756,
  399825084988192251050349707824209009492523801065327329949002071998504215558180720647662935168159593504761574902202636486964298186567776193712721427810492148434734083405956288872809936409309979546051879255675155162780090333476621676273287475032152298382948331102918832466111915479203332458919436003045558964192543237971662598239516504855680187105988929148505594379184521252901138632878847469267099744338301630352276,
  378792921878853130577198857970206521403972531778754849475298845009396874676847346954011391642506403406948703785823911583542144937048637020431308736030315111434112718601135034033905439095107341096266739279433538868422082150639297247774474343080838649354510440432553210424950855332017795503306251525718240683132483326150357633275965732762482889655647895891346470019005365405198385495064870094594973122265987480459521,
  516212365512525937826496765479538369182119427848609684825099936499875712974457720030729344465454565127532489518247190009109885663511227099919461218551741138113180484571460775091108464433881518765340688502983934667455223775265605732879547511201838672896645185876294399608178850194752414883827494586880810720281975838869222009256866139306508933689353598200194197427324462298012207102054347892891414205830916981931925,
  666859744459418739537352855931089265022410432658877099021610885240480756025445616705038960953818142426561131313187303907376179867102679426677098544110019012454478138040530360578489654566969706435433372149593864598205769259552040718847136192707457279492971105698376677857028224051985632557718538329333251590230584657729366883319297397892028542358774304336670525097393283661530074166665311809811801291949497811129601,
  1103845448736080953792023469755015038793687853004627352391296482132517563166360657466102786834357159527387852578417827394667224967315746159015185966849846108129178232056715662653652075476369997384641674825703922209170898631196014883017176851608065457231379821859314877791899172425200145473254197786586238570355813071364728631695277850442815280059652071227580248411378618708274398039089005340884002182651438500955455,
  1002108895775015735964877597643004769595131582079470069605343233569355241544692136756290927348431454914032000249012400938104560636100325049439062968127436744525125767228646813983327873546648747436825413545428386993671229287643751797454306491647004164515072046591027106137001853194093734901916858916644311597402874144445630236532015600820934609955590173699561873079051065684957778053424377453896158024032122419011864,
  612853402088831193529494178621427025751559874037871219533946835808571503773190156274410764107385311122984100184401971612146457271650383115357451355004751475279121676497772925111455437109625028457950588754946643077536251529923405676448222460685891694016400085786863229009981253454819147585253516762650890605271117596314752378672673483132363585824484993160758503996835020395293735589355741154065002007491015386018963,
  862436775712825618036365024364619910898743868267153828566926353998595072401959121283563102640399633800148807469143899494840061438790405571802490801113214898754898397673312139201871641885749276209423818400990583099843889578036540201928899998109860169263724537023514915793844924262014726815382432699503913900753882811732622128726320022777260153322990210031467554444901851092791595590375830048552586824998098642950443,
  648423780520411139248933294232725801750688861641961404622027649381861473292575185126643886543061079350922648911945714112481139331513532037111485909740331762476701427833821500043682710034807745119096875415492837459208174584623803299758495381801925375829864858855108842954352904971295949225020267629847399919511374364751974428984311616602342365506931069980020799690429694660253287722321847650689998322206334497451421,
  634810974493120990323409886599693833254058649641623250900549749593777836083095311972709277309996109729413735207960219950332570460706174044201917504388080013709804105027860405922828401331479309615044822909911884841926984779566713211173305581034240063444381045732348973653383333020883571608682887305407616588047637132884382697763454335235425372730943679521412581652733287934667270569053907940345462008889433000755327,
  824192448990741355227568453285555862787245958227779125584632280095220732927320969475614741854838324812770896077664682901373232065375048143024745843405425215926132331896553715115649573825788166485877376656623217434103765728977366848319209629246531363631021224937237444057010852735394149195627034320527797801615206111616897050030652435631920130342443379732688677511994930038380950020566921192217986179577334103360522,
  989885253703427418038433310087743999092230824299848007407124509729191488692983938257248485301798521789038485473571570975213275409927937752011444180686835506715028826998476031219707669927755849916943195980811082275657029275134801443130016691440624871030352652414175610644133253844578035609116839324650940147323852262638980920518895603877174764897534594394986966189709874164199208532320361810687924600229148108872616,
  698026584011570285199295682133390846780885570092030734638263853177099854493659239490564347656533866916487755768063010822277385564837742285759707542788350159536114401922644647401338070377563951015523421423336117754319017818891315150389085071944857629841892485573037708792587253262832114191611649818313940618034448430323293739433870101837320354090399834715712312688665355331175414111396587176970299941132534201012479,
  1095980540683217196171443140822950150060143645852207193813432703226746375775002026846438933950464599363552234944806394711683511497646842773473922913608523678497534733238889719643023171703709363512333708926332020643860908324848506822461259839907724424770463406632079685344598044376656903087125790331781479955447860267688642318774805274178247804660248363426905692539862237730560062330517284611636181882271717416394563,
  1003037942555116322985682752367520462229440976940934061906610978527698950638615200900005775433154027539585686245740064873889306179287290851194516012656024376110995709770435382183980026140672351805383701626004443261782911537161004358420281010284410348354295871539725082941631240728922200648078623780423859534070027741776969406018711372721951270942936351130778719213391207925852389543484935157767425152405671771775793,
  696501506386419641127250336771351681963990414463268527788801649445355331152177554658211198390583312840543478513237809543113284302658422424399623557764273841482932978814398037449550376470600062999795494317960622283664634877930056266193327488168241826389914679303411773696917481516282617911555337191418578573179377199516707687747676779622310217086418158280422777759444920442973226661572179085350676867670791359793669,
  472786232645247638680611541453791743287384337734009930804146093252043391042483669975466391338515851514106627564787217845178913557799849266317738091721843849580956669849781961002895234586967064430198793368970958212408898630173335831737137104539765501093755756855612526189644112664542367848353038470167349508940338210058695222284907718914680994284237084261421373554037538318646954935899068165887761178587560817325060,
  1079653636073026466797435071504640599422725515864513848589522334165454190065251857530930589618751448718465157893710750939348792021739590680030011700695286863956987543475900027563443864007657397854121120703619995553946043016563951400073646349152311210025885376431246377869771057012186720068063951291460790424511923522059680196603291894902903618611236706644588464193657596272813599237581444256516577371300654803222748,
  688021915345933032798467593683091383873690364618432669960037636668532013947486126873974528285454826240751814679591869016026948962131307544054722399111664384269616844981693561803685431426301566010742229156941793591482903295821320011314568409949243364844414055281694487063956084076819903650281986816693619452047836310271701064288476522300184851622039098506194502928579533570511814853189027642700940163507823477463569,
  492814161165401004207142776061212300436512787207180087075677604541595527376798829452730027657334502502047486560086756461440459300511422104326426072742591044451317656845846047462666316386801720065729538466783901764549074208375639745532908752342668576432599417057443932654185031897670094388187525331378783343903766039752984323387995796043745473942213044787574475149781743727777733618309437170322213973245540325296652,
  415612616233003628114877178070597807968702427316381320090832367703580484833968505673168167191425494852974274312773677243513044690630608841835284966994106871028020773267967001390686870649521635342726750743811540948792075267361020490199036050993235721737298638048043889365723188649779585966615728164981899555820876361649037932464387888726846746786999162527706290213462467629843478630478233327306782894459936202007143,
  735555569688724689914238060843179923533585588455741493909370042847555491775509870367295350782817290723203475137344206134990661789082168971986917899503423325547364590105751587541902031894050167633191145125322875189757266746869144777212926037359516052210958050376044186225028843867457503983484459157251645987574216247170273203347125150211748985988904101233392759162739218725720567582430625862386498853754630169864661,
  576349516461221852708259223070702912888473590048493066849669852731773723216713876179346209712023418111403991281618233878242000524947630501090095626079909562443910934944716027520804079683161691449364107510299463303705587380508823936030772409662964371868216225573391133009407872636170588967297907690254222636988606887856731692789878506105592448405686522897047513969372678850615542509713854056676810984501699955349253,
  1025381471243458560090207064350725210864554512953146423937834971469897877219761187498444543603091808073753677828337569372506948394045960950180714616353499468843164374770746679191844553303967442782914001400777832953182619698057482714038274913341586977831965694795901655899737703254014425432812953827382900459196523044895055469970770434345507733175824835596966727931071393758902756954640013934716198037999422632392116,
  1052498677070641023246749795972595698086220432125705124844472242434601959240487918327441152385573939785716491015186620280703139280995513041904960438710946108739799698105390979043121415360281183977688279880163157364305970406924215100128050756557088489397184886731235603679970315087867180373760060798777847804017773053121042563920247738996235853594745631607601653843281157839011906537488258340145663282029847025953184,
  684639598683330456354797061040901623891923693983656422854812346095599232952416616932509586025623493060920322293827142829434069932252338146814273901846862664230683585321933067316349761968139709547463604178628118761725933701812561222287545715724060722789381034788128430410303938202922523889418399134566624149081030924911148223851934377965064401693339227287558413832976928917887860391615453271627542187059362436860921,
  580064702374019470764702546984987119913294788850401119462623637067799065328917939762100831307280719938041970875139855640796745025764952843137913137992468219881636662421186373011609712543422513997033632589757808155536502629689937872617845915593304453192009473540878662811149644472160811257717310940326088981489549925803421087339524209637403449618310213927744684167698332345232153918252452468351591338478062639159136,
  467494852971705186990578744410227132696550890615810606355185161674929986239926085548099101950353466233087968865016161804401705377073870634427664596744397850437352363842780254994412170309313731286755645924627536297789056498792969084466768470859900512213258744450989996348709961176922089306187118237500538212788390981706041057026722266296079237651464440602613009996285387569364993692715411559563544916372998390583597,
  1094437780776620291357134567855589536580265760692189223859310139848779368154315024164682271196079759555473224563725126695012505499665421355848792798109544368036008508375136976928679963888421378110219115482897290734688877281519889555429433467397621055085068114419025493809968513555671845453786847745881641278808554918670115165584358168402207054627553711835378004731843091935604414964303467018322757310332526060534584,
  624882483003391066797951494237971367825143616548626128483580328186909964686034999179004858612352256779644723204154447061371524639199421878648831096289206872301833645946525106041220642063919081372448089356601015644526176779342446410009928165458950492596900796974889194978885568821246484720295312584509933686498237541142983994546053789922693601324402915912192071012320338138106841190626541748021529305170926452119764,
  850004136510508560645696180183508259366973073818589006765462569784276141385799970230872745431133521290606741468016004998506985695130153322654161356604121836358221396146968381887467120164460540491695134279256038370031616059663679620753148604744884762058708735478084168038271730821865293008038669139723054815623701894218362342171980481034748099260991596958670874615726446290561228227721343404651161665598500591463629,
  853337211857498518639265253837931948827474562893663772516659871823097628516188693776308240271558162448300488640970149783517257539992509870352781498785830319824151527839220685985848481030149716571798946377874835961764510152670661465900327329986894445310469664303144257891932862890164654907139702966863034416144942838040977709818511315174608039733875014268056672682675664882570986456212877594302609466583049410399459,
  475754479080901960953286024267519498462234529325291785589153169607372270415673426154052908835448500046388721708892279542226353712783783312984210870143031338655809368563803714275906521533036184239262521571220243954120243464704531317030986156081488841646427343081404822210885668474003883647309081333165874187999580714547740157671141335102389130082681640062386502252162807374381976016030573627629267026433759207380234,
  352806604018447084875607554179111273180056567410393321919828631864821731243608170738504991664394502257161436147441803488969263671763898937523462230373241817602545422599434939855212315919123396601078668650525256698881466941330302999503059489361477345185606242933880229281933448036135974256501268936529608829505355820404402768117344599127541333981292496714332073774054635858452324727686982986456188198238168295489124,
  5088937378134824585308596816286629033200785157333217839241463708793504751142524574816451916303739756672258151334235264230984372894565385995340979633408479901797697152927986421510513246574570694130070633724038258669826004186974713438752715212651746582510958716]

private def model : ClippedChartReplay 128 746 30 4 where
  core := ⟨⟨(364476797717/315589300000:ℚ),(3684355875117/1577946500000:ℚ),(877/1250:ℚ),(2434362843979/10000000000000:ℚ),(84509579457/500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP51001D16000N128 (by decide) (51001/35001:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(1521559/100000000:ℚ),(1521559/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(2369011/20000000:ℚ),(301817/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(6683307/100000000:ℚ),(1521559/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(3315479/50000000:ℚ),(2369011/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6683307/100000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(840079/2000000:ℚ),(6242509/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000000917/2500000000000:ℚ),(1521559/100000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2435478150917/2500000000000:ℚ),(2369011/20000000:ℚ),(3315479/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(6242509/100000000:ℚ),(840079/2000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8233967847429/10000000000000:ℚ),(722399/3125000:ℚ),(840079/2000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3585043267057/5000000000000:ℚ),(14766529/50000000:ℚ),(39991027/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2908515554557/5000000000000:ℚ),(10089799/20000000:ℚ),(3567823/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(664718807447/1000000000000:ℚ),(39991027/100000000:ℚ),(39991027/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6085907/25000000:ℚ),(6683307/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6683307/100000000:ℚ),(6085907/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000043979/10000000000000:ℚ),(6085907/25000000:ℚ),(6085907/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8769153947429/10000000000000:ℚ),(7825057/25000000:ℚ),(6242509/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7163595646211/10000000000000:ℚ),(6588459/12500000:ℚ),(1339731/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3153977954557/5000000000000:ℚ),(10089799/20000000:ℚ),(12929867/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(260330092239/500000000000:ℚ),(1819869/4000000:ℚ),(1819869/4000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4116983926371/5000000000000:ℚ),(840079/2000000:ℚ),(1416861/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4002204266207/5000000000000:ℚ),(41769489/100000000:ℚ),(2767039/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4384576976371/5000000000000:ℚ),(7825057/25000000:ℚ),(1416861/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7163595646211/10000000000000:ℚ),(6588459/12500000:ℚ),(37789/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4269126144091/5000000000000:ℚ),(15546307/50000000:ℚ),(2767039/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487854969091/5000000000000:ℚ),(13111591/25000000:ℚ),(47543/500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3585043267057/5000000000000:ℚ),(39991027/100000000:ℚ),(14766529/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2908515554557/5000000000000:ℚ),(3567823/10000000:ℚ),(10089799/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3846492492057/5000000000000:ℚ),(14766529/50000000:ℚ),(14766529/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3153977954557/5000000000000:ℚ),(12929867/50000000:ℚ),(10089799/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(121517887063/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(121517887063/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(121517887063/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(1102351518631/10000000000000:ℚ),(1102351518631/10000000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩],![⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(160172119503/400000000000:ℚ),(160172119503/400000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 746 30 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404597552872768183575647100836701340100324471306870098717927116215593877600514288767986474081080755526649683884299360301802673417496222527619626355123374473507542309079555504055699814503009009637119497636117732656428639514927433255216884620640512 (-77345093054341969876567101/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398958418276267756175461995369184792463606895503076261923075006814413542845677648724617739841171772987228027671055401905782951111967898970019094697481502106680059098426430834571108416758989065992753693022529446359020139311163845465244044395462912 (-9652123139410396940391747/2465541406250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404858881735288135157305021228058513142774285049793448739188572030536206158800200283596788603316385868253516481175827313293745497094607102424765162372302217567666613696520389304344241988567131903331931555916651914320902596582708609425978404552960 (-38675516057860055527849089/9862165625000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404581872620078365956745268214800150540927715756420140994865088154971313018849374155258063040304266650974660178140357030006884535043966023209642315215692339577439968072174338596527111264363745999048869103240317910609525588203910839798384934002816 (-77344738369029100940318577/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399056224503594104197156554823039117492820831033294887120779373782428718751023882563104962372441694163481276353301312488704249780988775126707356538584305368703157146958311133270169901787712673860833966731602932932587790352432314794009784031035649 (-77219207316349407538933803/19724331250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404832183630625238862982389354616630125665401530859011713450016190348253186038075969725491013561851049113125952480142983325641316979925692219886489580930985773930610485576709055937308307660478417181912777622566714357454593262917801651272722133120 (-38675212623446136429141363/9862165625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3385955529662838302942545303534963458283095435488885099011653849501079344268331713958299143865121556049928927436909214948687197206143974503519828990817335479050845276437245487474757200384932802031251058002309047558148011194262954342801421140934914 (-76921588322695286293431303/19724331250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3407946094276917276677707871253916960718694939252555987296398346731160951584573964134325756367213342009683703692427316432479371475848353119179565665051048923270596037017510988662745152303781000468899630755902203651116358348648383366057472309772546 (-309684662265104590088301111/78897325000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404583174966647131917597049906864753145249278432604199694684494026767768689411909496401189952915424738942507710765959391777268613371280036179792988170435703433237525903787906846150914457809466885193722534023492057550165379462150619968273364840578 (-77344767428298788178666303/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397764166472566409093985490715856330568142048557460856743732305311478799668567260199607908503576081473997188735894997810720440192848386124931715824200159682424019663250571227651802406246769917505038472612616594049884310910974487749930749812023426 (-38594928529254724383244089/9862165625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399526111145661219358297148839075834309726148797896951732039527865269602054482358401432155610043111401405235648400182081231706013487581875458540856459947207411097539870367535441623836441997349347549940233221497363364734594130371948832738134356098 (-77229881732145708397039827/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394582117053788374748975481303338611107505507252813763231495371922671391741655616760582057907804794520425743958078173340684689436710817827191405574401935220070113269085564077993645501784652597727920307378051613937558966276854444803654279517028482 (-38558782357646660561377839/9862165625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3373137131464362159051556156407411713893477401199571146040452968159305492691441922839861751276117645924887613701308009051371203036947558379170460841540767286143937598928486955192244557178175398791866468089346848954063903013342227178656943109283970 (-38315190809824185811346589/9862165625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3393762680592623355542847571807083359660892779490092723978924581921694486593337384615139849460100157863710847881790436805516664759177064799438715119035035593706976927683639709167507168159328272988555542701223044806218208686881833324582448720744578 (-308395795608530751224947707/78897325000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3409299675159860681881338604271889019537370510303785052014172171807879567633523078295998760058831946025047040719351716112410380199047667913364552571608685279573306696177089145247106460628634385303675354908495785181404688884922845486961864600633604 (-309807667777538141287780593/78897325000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3408889592272238459398309314339193040549549682478854067441563361737787261656038838151460191100630531331642791881078258036540982784729367707547138841623274261837065330110576066680912976846330010614639827210560332315983010169203050816908164793024772 (-309770398858304682850450593/78897325000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364745591582171692306677393108498964256925576293500269029506068824867425129005664227892131083252803606254668648387237652330210994934460171316401825348761832205156714303107197557542026809230078696177675787351177570618033042108788896143113394462849 (-305758978984036866414854487/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273791139789895652229061844619179198951380584839101014438276098008384617861647089166557785608761449302477715668848444870110103187974162537571192725847522872912306384343598374060639980557325722992704764783966169444614984834360781071755966121853057 (-6197418158519548525100833419/1577946500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3329236044456330850134589060898434306923793176817309331874962880505821038434283526920525871370007902344289920765837023100181044403856793636602681225089168575922204878406420495276131161954046818821763039805352183949735180082681488591694728572145794 (-30253217525230252529913129/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319894468799042554514391545800075698164789887857254163613139772623927711897476245163578236197249157349544021162591055729207742557431845377543870099876701896322200284061460302763758038002264841425164995481845503578329735938153763787265931921109121 (-37710412175781575696338773/9862165625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343776170865852774777991813865454922662779205088623675276996696190555009598989945461267697164750789436421542460495234921296589988517280276079553596281383804626663650636349376668120721108952035129674471786548781094143040364275835853664989816631425 (-303853456043794817242320777/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2603257509845488272636932810157337657180705674974683685961731328124104278485949023602685939391816730685739003541394581389359870421045155926251302069596301931533086771023697708470598568680205098278421516298875571139349580367969363391175168782422145 (-6162797816430036296407254087/1577946500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3383237975171331852476150495752040058119426428241264989012465334819798925998111557743078872132154570308889802825570775936685973010828893667934537414283294145267550344380201077980433527053996608815210661475179197076745121958145579945870825246343428 (-307439404698550461091998093/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3284185740788951142924352716697788382185623331546542765786720081985368550525379588631322648745544507092600041214368934428832240101560293269601921068674863409976523629522075089550649359087411373699882030040388458285688356906776949804057811119718529 (-303156076927146703990116987/78897325000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3337647406053300632907119612787571439595086924636064883471538087986693126534993821519153718882098340862026034999302303182165318291389924078297688432876124271689818251659824185851960832152352344909989277590083883207282431100824908788616081573069060 (-303296527985944984771416987/78897325000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388684805273465402685482970593066442008315682619895764776687197979047229923002339791138993448423478475607993585888121134223586628662579666822724362517332222813201628012530113119349217988879137544552610861686842661293694204743974568066628460474628 (-6158687270368626139906324683/1577946500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3328638944601411757953935443252083994239590908508804044969979670057410611444163353320772397371280798709665029148662488979300670231980679320757271151816771067002655427155385516577424037842847422921920239364514717211391656515095885379678586114261121 (-37809740211297751883293059/9862165625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672178393539979542779871468161471769961709820218249551840302225617087594495256909819894847763432541515072088307073400808025495491586599693991638777329185821969454864752403789162033402007972308498191888854399722470159425134243952735927919236284679 (-309255452075953174338661779/78897325000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3316965178802361137452897739505657403576219128522116212703905972518608382943509156301969306018697395980219733815172644959732569717649454777141768475785509333913094681201261059876018915100806707315635855063346837805718322660573331809855107227136129 (-301417103494376704156640961/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2490553062897344722939039328756438522669904857364930827650970396095292866588875830675641569894746483273894503977709341829200311568617737465328471773445749896880678295287223157846861427285190101152167173824020437593174634848698678041105323307614337 (-6159846814554165022295997759/1577946500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3369834094049331783435975781812311793276035341131734968740753940926037229246430520261266365055339535560943003862603879966924251360819852594741772088296994109923913785994081971063802986081261183698594704507563716134455068665377438363367016344240388 (-306221373072388245886932927/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3287636542445691916121994949983352181323849005838480393578605172285999625706202424430784285462447937283605216729346322863041940862689697024998056803075166273466199439032696697908682044660640021824207253848847439779110588396749131325933388170186881 (-74687994724983133930345281/19724331250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312049732147278887524494227479657735431844859569888333716138818056091706531997879398248925161258909715056946624988874603984624301076379135013605298210106637223472303198025476919230550591750907830582524840611770969750632315152452062311323706863745 (-75242607476886373243574031/19724331250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3255691413691264631871100228672269959626745251446977282342655488948116162301511792361480914941987420631439641492917929640676722908871927831885294029840552936261050462701882970577877695007990001682209066810275134606435911118409369429701774043955460 (-310013618977744118433438513/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106087946062897658647182158994593841704813969081609425801052462931976529277169227949163303176852337711955992646643320825132823718571600981104918832411547376163888833633283300899081479391238487481888753490981726859920025152921384856104415995383937 (-1231036051830918255853046169/315589300000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3404052651068331070159046292546045075933038245441012192348032999704962028641236002808058864721554102624511003295213337560847046728498887324562335630772770984522736082520214080795707711945987484309207262749903531143807487379222988638141278480154885 (-309330861679093089657363093/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318594596688601635702506015305186144279971357687318050066606428114095333609894137200219351732504466803653070458897340387650837565080662266762813367477552236700388846791632124939662788012207952614787159785446030086246190968742423075245073180573957 (-301565175262805926982865777/78897325000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3402370045348216050088178158127488906139933802149899529824321244465821355133100202109556151539019030401489955919764861763789817399244061721792747330789892136584981745242357545338235463369958489028402043453820057963870263117097028530567540912603408 (-309177961921412431860803277/78897325000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3371902611104750271961564031520686154326881509014908431828929322548353288636929564222581978026790050141454260953906308945879616965189755072431227908616065650906509989209643731978587484581469814376811963335870422232922474848893995224808891780137089 (-1915058412654556207595487/493108281250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1321580274943548835601625555656669580893160679855751706177641125417570830568386079416413930655868568882307304129347801085640880258641140906733151621134491120030555833277720689359193229682332715362045297355531529510561612820877753638574975359303953 (-385338853022753303972346987/98621656250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2767353073341915047620146068962707934282578850776983076278389401409106735975159535264662296011607964327548847751258989632511085460990494312288780839423014712752653724537986736683937945758748473148274199041118424133851038301040306160465955841556741 (-307699087426818156087658461/78897325000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3402593423831717461219080026254087111229662973182014917131704872279791822691489848654788452641712716008636098874878490141962732913621054963408160082339260037125135545918343096280177635172819724195691849197049996593955104271536317557036292973764876 (-618396517453750640951927853/157794650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3049964544880985475445327862452771407507614853413067775557585619484592850768940444291595880290715296284011965938769865540988729345532910824542190323197821446623831609684479011836607524766284103417222073334890866913591307602540526167629428496289921 (-6194915204496231584939263773/1577946500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1941064393844701379555622010966333965831034239755943409117590488251981503532925602057815778868456287038124524637001021330812118170399114431302455813612963012208428377905461444560717200032294725576221089092919563525734394323950041179920763415736594 (-6169487205443806566380119491/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1493271905037869955889403774014734638605537482061006586006684138568552915315807213181331842916655097378820681384766673844166660359684052402007198542298146854239399647447987369058812352168671100832782282299688439187161043537327247154370967228702995 (-6159537174954226707595083537/1577946500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3364731135535256097860430278251928717068128608838351453429277522618165238222972514202801331169095667894394454391377605461130455147386785834888553377514815359861325353516452905590785371756690994564056442826862191745618081786644785190762291706331404 (-1528788302174915954663536179/394486625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313307564510475234293228306790389622585332109544302092573928701678891910443058453698561523869220192589693327320109411964505651362229246885076411942834635488282306005141271966502648554798944823621604720393674821152384325834053936039913528495120513 (-75271183204097313636080379/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672718711084493518720418194306414147389597038616957000810874980764229696403004111953422485765024299237367723395909441505396552873354266233191987942243739130585184852273252878315856925888219657037052939485037509454683191985565023898496072805769345 (-49798239828586214724078987/12725375000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2688861270759348510623045350519026627053225576516669458885375347246782565311657197897665847078523542788256671758891747565153116726293290686014297125271523751135879250801344058645761620225271778316866235077328453525074230190652658230892049358569733 (-30737727634857065717949/7889732500000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376059414836503879757420358037009893624296208834693086665324250356333402638430389892704542986861637925379276141796794854668510636548861550731024522830569516158597384684306095534090265824961423152995073503730837264946952109720429956050548358553861 (-61357415297709533889369369/15779465000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682306326055582478165116625284852567645228840633794723971752223826664010246153383626623388295821587747899039745240814045743274391845272087335092203633733842301569059118126967081088482679896384604242931875778806164881354287221587718338538586157317 (-6198832589664083024777200431/1577946500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328285175179429264114565457726304097198868909666410902291214815583617746568928929804291777428234945836579397686653369779938486734864150318391147649335176231545040806566017451608918381889248181878438013367293454947629607829823212814858161148854533 (-24651022725331010607609/6311786000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3373747932005187250697899854472597860096288043359328022327331938453350422400351698764138949860946452690305638386363062002170217601577325374937739931973031884603492313199836457201364215715491367839509660653404527526784027606745876976938003314827532 (-6131540710940274558095989773/1577946500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3017799736307312758854255381386874731764085336513910094821242391727926596558129417236277193154604066864655808712720508564842832550128837638489147463761268375791150477426171819343265023909030405406971095396621049625822302748974937453046860802752778 (-6150216786103692044010578127/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2170514182628107723553366610674916097996489852499604043434316614769817607231387248393105351717384195727664579912291547250223523345554920457099620591407667129066704205951932914015266850809842338487224587247303178102789715784676821690196814029926667 (-3083151606582338412319711287/788973250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311977530053498183823584160059702400505246563216359839467130218012390611477157714394036348473215737894884702958560280185077818245516328058371065745524009884776468358738631111453622946062263427146304851183096513843970886568802999916432696532455692 (-6019277417146071685802993463/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3402002731521917394165562526133467015008680187838104669660354707723393623256839954704778210177181794793653378827638196716459081509063204956374237492987280657609467440662158096411582018503060264607575935514910550939036842269034584999309030854914316 (-309144582779752941893206797/78897325000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3373994882961586049278878439628705915183631282191188911528398649744584801732221221565949074396891268915053435738777902074045587541619476703547283930742525213005727747495729590191381844749472229364607625355196131168119706412033986970439445028966531 (-30659947521826074452508129/7889732500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3370917307784566995056166660859986844302799763648555014031040396145995748263869280138542477159207803464930175622371241844393439132685707286480244911554497184880978871603059011260433198760273183956423112079639234582174715364523274745781603150184579 (-30631981122744898819316379/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3401806936738745411252000194142451888277262185163410575081448821840739236339807528836235081008060238539511563965804615134939143357402558498020932304371942107784735449181165088414337083213386602076471391865238160365852946192514663531183640704680213 (-96740417630711501911229151/24655414062500000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130886213597984022624060417621555840878432484340327150768267380698372788049716575699383175258371694750530270037020551319835866392416782894096759005849690632452034336429170586651027543008571014889139344129374550872365221277215070147308168388198678 (-154218678555234970843984413/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1964247569305804363600075843156707026264477116018935664980636202092553904891411915817678800794422149637589514480608747278784927938170942621290761186664472726263638773341738039664345989314869404230710025602056401694667037130681434411758880190284055 (-237829894298097658538636991/60690250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2356955330413301667067037418605324049079765615550216550299905048427019385232065710144898482759906947660657450407482041727261485921176795114895736123124728151419303288029927517056634221708381727103408109294679148467597831962721352419330845136019734 (-123742948929928759007618199/31558930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1293975841256406788133216523673481485128858860604662252414627128322315928210220435092200762125198439622586185631354844658769397123634084106470083760323410781773088274947435489267421318735854266866509715208068602849171114641899573436175238327091479 (-6194537528455346092935449907/1577946500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2830716088865806726637687800038414267460944949371637897883930004240986939420805424806743199441474840930916853132631398963689300275275949336066203156834923700429584677240215591398189996608347512757195907636456988179193744672076866569549026434457880 (-1502129875997462475421947/385240844726562500000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1899400946617528354208790596568461349177837725492762388627209742553205012451315344916210792206224944683757633435581361543400956372046723639984903132700993636528741727737108899997050723426875968959247030661809884452932899486219599721561723497693464 (-771695281213528015916328801/197243312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2297324032701066802410807053888236592339577910782890410682558067132891207712215135914665102430528510143946247544191792889074659889098910137286423898992375760338508229506526048337051242863513773293141512598966564714616603792958932514445526531490072 (-3100115693017660958284596213/788973250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1595693127665531682701604468907487608660511239898235854831780650313666837349693111093614604218503902937077405156802516204463286997606005749335777165075750361830764614695724552262642589310318745452044295630158272191477109036521473815227961977258265 (-617929320075745724246665287/157794650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1014552305742606010662594727598982779048777420043337803157488932339371906477215282000889562141705975253310789694347933384130358444939782509367673948207198072279383623103488053593425803540114535479584662871095361677701559385792890492267162605949209 (-3073540701833659124432563917/788973250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3045177118893628811638004911819854360525723735457930854543675479624728095008005449094786722582507757947046294187466193146749831876588204892078642240267334661099817720309047624292068182748602453564314496742879004342319721842827855572188805345198211 (-305604933134339739886755039/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811765227190523105546851546002913581381856505779831816090891614580943819093114014275280831129673349000000759128985496248547932682222909374014742156102964444285097125352311731431200829032453919780595893996596851383375940902207576454706982984888451 (-61969890998401373995622349/15779465000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2221981460403741703539029762495117429391593530226485715367802521271804259882175443866773911968637065446506774115540002717529537879821833086847496245862287778927455546891575452381634585690698731754642960086739690013341693346910014808292816563912980 (-30805017880075824663987441/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175093962478515037585242954064146818061426980102767505528195222433338439962416787693917983396824868891888344486029576926912814869323524142420993835730330518686494865431347376288379986779163306599033198936985701041098422775439280651891918384578837 (-309268945464674474599392519/78897325000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3080217222175236133906883829558145576530606642827981653227108434959827815865886258361403754348318872138413448222651453080144805987892758546850351435924165035336172610293314887632198224344419035709795677495638664129246577619817462983623356710322437 (-774386759940855667889602431/197243312500000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2640368969298033930198048059575140793997417898187687705144910870326394406618326010597717743036518777403300384518190176734557963660400020236491340623837179686178836273020566798209438869912040349982569866659661044935794194926874554831374921378619664 (-6194573167893157763634787569/1577946500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2220983732697290838765747787831759547950703367401922306235335973227226056829785207012050631623604278774396196269445756906984580976079237979372334242444617849665414985216480748093442856440461122021925340128581831177717989710851699769064779808264464 (-1238019730685651736243377667/315589300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2146752869478128268374913372803711736003378764437493622220171231925650045681219192877060673708286690090069214295766541102656541600471204735040028087832692527446092189702612512105322418427070111462867991161665248179457343782106144477815634499805456 (-49975514268155686904391141/12725375000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1900364995641706717271561283166772144559026710560414734764382069352895630806965132270727193336824919874804912010940065069367866850894389688977091617025557264525612828766961696942438238586150108293460595060577769071265686352798848606604693544501521 (-617566472271974193297966543/157794650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1755188047719517373142062224074147435786571428150908789942344685423411697604058194135075551250549070072652662829540759863851204862692991248010453819135042068995441761852552564001751389279126591008512939249634689679166594914781581152924284164198673 (-3099756854628595479389213403/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2154844218476182843347331554946990296157018124941618738547809824489862052699466795067167865140070746933084182043245507438673781102406966119078173300167684591797757112869102765253729829315965350798107398744191281005055704551221536227804426874802449 (-6157041013484332444060256001/1577946500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2487381145734872895909372991135412779493688693826739625345940018556292647569628397798063788671969074231223156936060747570129032089810273675944201319145110125851145914609577184522052492389515150353776675758499579940474963674570742159729645530038533 (-23672238178834568229783999/6069025000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2655894477168533487622132243545627011259896654260969541751572890805565743935140919223938936547563548072482945743797033719618064546029132687386463448702679698282893679801524339932299922093757744863600775225485687909830724554508789646773595338010900 (-3094092167469234504357847623/788973250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2325110925142514788133490021634537508339619497751560777581030800495169085529017450623676485697747446974176164147789037545041356211633487366321178135724659161886239674408032441870168320651444352198302879209090717246127132133735301854484556650897537 (-1523957129863095801603542487/394486625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1570185784517530374319498730881825608040682406284726256827178608462970813600712487833163520374018391463200080736578292437476119687206627588890655342428609175745776390070051398873495053765196558398449486442187881631348270117333802072586165798519063 (-1533243820959303724937546841/394486625000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2570725074882339789790673266972986586648114051975923801718126486749378501823857170915923603123558596431240914719869574291872696566960190076777425973715689218706483965669408471432138131381856800547673025949739116243276987295018480861068476159050008 (-1541266677937498942195095879/394486625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1483911054651361651904451602657195008492064256814608888178330470114226205805037102824887892393162201787705588249589075471645946079348693253203203914902376307592477186421066593857183752388371244327738379514345762642262426116990916965604781698421017 (-3098812713700321862605017393/788973250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1291325487847856970733178791946562293430576246644413743965782997980747659468613343635402090228810163923890464049379304800623493067570241862000276061468161039138245318681904161445328239251100362284585782577719181654346086674228241483135326162698501 (-9766226657767200748894827/2524714400000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3387102428145293622243397055309971364690480496114370120097570896571827678514038467698969106531805377990547394207940380392511999152168175779121220928602551181708130985871399986544620096098842676013111093736059344753983275598170576719852900433907996 (-153895287884888442555529413/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2030736841721462048853765958569663838674736171138005436712016258855127197597220497707226276289582958941346560502118078600661060895830464194109879686895437689111450892006771366221187388792069484774302441345830210282339862554581667878527599026167937 (-3054470636846197723048169763/788973250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3389454856752737583595000354085805962121024748542887370183989505449953573093742313246925143684182643813835753381761888978154342152626300632572170227294285829795383441340542210575695119972386174744968964081996705606571149064982193766291995444494465 (-38500542897510901918736211/9862165625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2327779407215304408826370419891983170788484195488659322723983886698628900323963548749603133190081995276060535468256138054450142305279317901502432877017726041126351033245797742743866194272482205771926075475166765891638771119808707320138692710543644 (-6134912958513489086971648317/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1925950140973735884744363291057952839475671173155608473640942159343144544754022993829944820731573552962879942974521010867225225619615912447024724029621550837103023986972817450529662862967858604699976621499324324406109429115427249155506765440159873 (-74215138175961807206367513/19243250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1866310299868008719103583555796184342545533169160053352809967516704282288099059618856238647155985383961972330909941665445575316143836241556768304678628232125299536534702650966846767288314873579031316212535048650368402418538062299376029668944847122 (-6145327837673729314591360863/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542538764097585196828366580258800144203694830626818876592783163987561337067697620806077298440105978355482509454280129207410070023295334469053556350548415865602084336915160076345592748393712596550994407336306833861397923276700193503296149418111251 (-6144791836495749249500016447/1577946500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1808271511540251853052281457602923579701436071298700112929082219262162094562045135231962983058035806981973761590548151805591714419119303880208059730738530037161060981562888414464570343753528029858184813207420063630775100922284014476042096718561554 (-96752837059935862621843479/24655414062500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527050439895712678624451582283121133105981500725664652017710655966642205692219504138544713874257567637833410740496207567268062980768224650358109773292347467214818354501352375732339253733609867640402113588821193173357177415940845163834420770742547 (-1229246671802266670191758909/315589300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315046350113405734237983164578586698548116754547167035008897461740596319177732476759728084801803530674163233505233390654033145313142444619828709043056221720756345351315125629889191420679684985606170901271984803205099429772029345117769187100258579 (-383523597376963247123199477/98621656250000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2197925816929186444311620982625297995162419329257141115608079887513417216241059219687882326983447937350548987272022691404122008989807587244798572599057560292890273010304919479806942957502151473529979470893958092444674622477578286902381713364005148 (-1560469291729945715309523/397667968750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1843872952239995816823948447275594732208686753364760454490163822851579166645034218773332206995038474189547943245629790283054289103652019151184095288112789250153725188421363762499286591713584330248885003408936484352482549376931860861568104633872668 (-309016375056120654803908191/78897325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 907674401062230655230581276739197403559700284833168326347898523286314550796233559734066014747365108086214359270108519031779481010178935301268254776907572208474221261249129390230033091435090872796591173091589301057629179688261224597996618443841665 (-3082665410835331000060356459/788973250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 950351646952515123353886869105213672307779989221673646495522766054859615406735021918562884619880638340199737227139385667107145109435728165151118646248713988721891220471502064565313888363748040142362685466152979493025178041909353592419486197965074 (-6188048235341846716591681623/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 891869487758834341810887029750683351971070413216405430070589316293444055195792302757465351365747645256833072438343041912818678517345568350329023095240736230629823844403127249815720015937747765815042976579736366508613214796881816235059535559217427 (-307370335972482999543377559/78897325000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1066610979095187831246941797704060830966729566943605827186506842661090748514603228130086839415297038116015366061192726590328868700025680338878764175377292400519272469326078658708524457644338763350993399777546096709938708474548717567965115850780946 (-6178718251888174002797962569/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152184134864678444969650389977211934174873331328668242166089231764705526151466965465794444710703505813714878502267604510920671984647562730686061508411033562941513978559196434499618093358147181363819572292261547702092826453316937792244659591745810 (-6141019192207315316149029459/1577946500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 797388047035535809790434753452967034943701470113620706087004987342703719711783017409900068864383939408667706707880948760041442772734350301826676511959887412059574684846577286110031145757057211325608718302367135370499671564049269513754082373308691 (-386462732312435041771205907/98621656250000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2887626862736358020128324825426244003738230659447046114193879787616975407009672271924116131572885487509690850863030338951444405394279621573470395583189405144184051524761021862912923835173180769615390867520170868648009480985489212914866655025635594 (-96299509730452878387965697/24655414062500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2714411278780947943421253271398005587682247320655413370383158874072373349649367425342389511184258542237739391386413116820447151617090980619408315209092409182429158395576227920962729223461510048348235353334872234319580728762606044329323333832655132 (-307421744002337953481571987/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365073403562950296661142561057891722239074810863055716048987375711619278909040487161373182926734351191990444406928438075495572582777054635223439861243841566601541388543697040512840574452094743353566267509882825200192439051058014488504798769447041 (-762941518000449546251140047/197243312500000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2639253066663918959350960075926744867042599692411011555826784540284212072362619816747183675876906737632717781213560665627214196664299001460094450846519908094088634526856615091080174550332677861129756981027542907920661297033873579345273668129194251 (-1525479880196906081858864679/394486625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2254706720799884499835708470206894230517477160367247617575267782254200423907927681174383131370719921262595783436724379135402779111676599126334288927089245173228133960651578382272031739579246821071245364625744147694103510438432596826669812118626578 (-3069688234587069966667171917/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358189434022012093441154180357818479231145847879859076930693297561648201864233529550990988874194790742328342890943081381431817129441226085962393596673805593028726579287555039329215499546917331880083818365273534767128230281635866169920027777155347 (-307593805689871566722279487/78897325000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2303070194138601079204705383362771637372186536587342696708576896122335342375715188833023652542523977418846170626009353762454692774111844568251047467295999906842530563154261207547636824488154385094018476412620928328428271963663021974014930198675740 (-771395568968621430240925071/197243312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378051506847089077293888344971260275085764282819349957170268854100920479460294461455549949409394954672894549677324246671511485009062660734140142984508802783907927148045349672195494897918313709246499697169101817157875633054649022755063105353846914 (-3023346268053965758548331773/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1555960331085991657754248849306756510426079813039327458689055449083967579723409508619640852749647186753673978188369653516110898400927699011493915817632815597585932758148828438592622438063545182643155381724480711881304638639873657416212663462355072 (-1531586929136393505898137951/394486625000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2692185979221286581390892801551277057641132604944851955248867738637983814137192114483052976958467129512267635042763007152702591071039503829147420120722763836631330276340551489536882430400583622677040632267065273230176796524366414504727105309663516 (-122731384816112025060583443/31558930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1865049081403733915827076206586981822807297774837614899432026654731223252683433429694516272126172269706828373879114518700797065131372356566420470163099804219031176495332707501168551585023355988422739974389433178052832820993983249040969009135440156 (-61432404717393880461639/15779465000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528525228499740849971591854998894802874397066354186522208172568232648834309826049981147432386697410036797335829797575330456897285904171524572024929974191035669425954941502439763156911381240147581812473708879217392721175477069975740091082258391169 (-3073119329195335756818477813/788973250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1799022037832317626559564511306101356684208791517507548981539098463898850201658311503864652402659743385852535157170303633196114508480613200121114389175743097374988049008535359273653183278009407446897812988189177877607813473435262046041615821865227 (-2421460653519079000415517/616385351562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1027406284049345199570857498865620274454788384849646400284623423897430749225863387361106707463244972266532295605135743673080595877297163085916347764356168902512632284661219415770919642268775424745758997042568074328106738909081746840677261057491211 (-616440677485514639292029049/157794650000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2846163169425926133640205686289994741962556717915273239401897688290503494712982301470602205609547730602658825066302565847743972255402046461324179751397358566183776971044391778074227634909167070762080395895653745810234001176903175177249230157955356 (-153016668868698041933696271/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757863134363495293015987603002737604515942204581536186183658581397518427050840077338771917793189177631030182618153558305299743916623545917599924565050768198019817799079817696461633607033938838306301359167156275806858248100063347377346055583522945 (-38012671281916030298897823/9862165625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2378790264612394407795226909401039052562295894849091989538440716785210853783240892977662861424296260746420011691535923418903919936896539323401598042810430381717511306761729098646376992273463383274996815735017225685310845682907915681128963148792074 (-1492893190039523959714509/384865000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2182245407957779166797126567764844110304973063354619237648672184537668711504547707679743982914320835549672055074247389068357375082746567236188283055481417131439868967655818387415632529953016270069979516236668394689114159572354116526135387726622849 (-3087215832457289008094947083/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1279345800839766519284734874936621774134770234878475433119565333281583710100451483649547269752575682858280239968403450746354336953723480515952398847430418495121514464146996370149136209833670862777747268012944111056675133224566115230932050772938881 (-154341899109830120575770837/39448662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2111868839409341047658730468737328228267639884697921255434627383545054517424825870990401034665411316395680186231632352275435414597348925498361958006725418118203551313584524670849998409060753636864706288119305167634025425331450910649849457829961857 (-19064223461808199274942349/4931082812500000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214696368119575441294170299154797319337725354949600236502756597302526595762283175363415562818198814799419977348534350750368730635465945087355423670899228805312973184043447041432358555447552662153132399702896628595706905635151680470422575571538049 (-307655922013632704402271987/78897325000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2056084204616936953285067412485398609038807801682975349871200982774555766770956214169793121730463064490571025512598643519677760456987449945689876090647607953061597579803602353241267664333671095288511615381002887004460275903267376258782213999661330 (-19162064975643233875126773/4931082812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835284497556583854057618504657974562285986517090779435202034098061644387947583246450845268874003929747602568633070546298282809809008613198863435792470393577091640162140519641417091430850550572175776593407090623607050339971650484482537161004970259 (-1532799984299605320201274683/394486625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330305580204423836839288947732369615962607382065984243532387794537154220290245084271253409859024196361870627424788874645666845306610097233917908381537755315903324374738887001259771002296463860033277897425497006055441288769762432981893544566034561 (-298497920072229049564664487/78897325000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1929673497720420294432135131593993991784511122853574020135941014967481470428529820023268084788549647225898873601906095205202689648145337112179251630708228416620424808930996410320932760915051591304870005111682567774048327481192294729701229574066305 (-308149888957817801855598939/78897325000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1420009779290534354917424204886598420210061566897378199295221477236751713337682675642071897281132178674780606551305990254004454391225185086647669758317664315260718744342448482834512728513523158761414381219857369538343518746438019619065081058742546 (-75136940446905426623383179/19243250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180148459002676187800590903008605123783850705172526381932391142738327201681662036502478954904303066625097025478000194228384304751187258122745937285284136308198377960539126660335439361350760987863966178321543703700952002542950430535165190580498707 (-614164092938447802194458749/157794650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330305580204423836839288947732369615962607382065984243532387794537154220290245084271253409859024196361870627424788874645666852534626160311931636583421360947973310162823820414382536513145823153396404876784066582119649162361115827703252289148653697 (-298497920072229049564664487/78897325000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2334245974680903392020034062071743625012735562834023001673487043230959910448079815793476238481269064528467046349310064021291025519048284535711582820779993011485540663200535928750480510641267092474596610832438479372720611898312692448428122711658625 (-3085275346548614900429259669/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1941224738754267030539461675486975232010349680776430583643434739259438415241830170093890765021416694834575293755160794211158877446722182305240348403119940699096162648427401184837986315975333910814383452615339376409914667490638859895717419743867009 (-1529214325757690306735746287/394486625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1975788599942550658198597723138405223367156413348423337071473519647797765676035328244730038747063566495095036336848233130526658872694603905385549703676906364413917553011222757616844960704396270635148753600136747828734808030397408374608124921622657 (-6037612429578590422650972699/1577946500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2190448732713829255956973158906620078751747950377313275005564819710144775080743585136934061813337582657121096351773361438684510807560258964907964473413960766438452586448352069539213194767604513061743998274403007377033028973560989060824800568996114 (-3073776831529043473190179089/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1799472337181988408321964519750514764680025218182889121045527556134573522712715788817261349678431535528363575299639814917967208993329315700606945309497320428390949895648271795070062424701900688975709905452690070720210237583161513633078282489528449 (-3066611595690929254347021777/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 733725231331478266130622592788730732850284119237692369711402311770330194028645167985442405501845841539341775298692233407566908643821927134309639838528015826285524925828607889991336256413524661454899893084018395869088508673551214925146283289166091 (-61563833001131048472791607/15779465000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 353227151636142917356630060229061193051175460280500281895370843236347477569134671149559538156228725392994048055664030926285072133287644941471311124679167362184468316513638816463605760618337595249236956351663273129860320222137074369381420166414465 (-3027936991751051075086856379/788973250000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (101803/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤746) (j : Fin n) :
    Fin 746 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem supportThrough746 : ∀ j : Fin 42,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP51001D16000N128 (51001/35001:ℚ) := by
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
  by_cases h746 : j.val<746
  · let offset : Fin 42 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough746 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404597552872768183575647100836701340100324471306870098717927116215593877600514288767986474081080755526649683884299360301802673417496222527619626355123374473507542309079555504055699814503009009637119497636117732656428639514927433255216884620640512 (-77345093054341969876567101/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398958418276267756175461995369184792463606895503076261923075006814413542845677648724617739841171772987228027671055401905782951111967898970019094697481502106680059098426430834571108416758989065992753693022529446359020139311163845465244044395462912 (-9652123139410396940391747/2465541406250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404858881735288135157305021228058513142774285049793448739188572030536206158800200283596788603316385868253516481175827313293745497094607102424765162372302217567666613696520389304344241988567131903331931555916651914320902596582708609425978404552960 (-38675516057860055527849089/9862165625000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404581872620078365956745268214800150540927715756420140994865088154971313018849374155258063040304266650974660178140357030006884535043966023209642315215692339577439968072174338596527111264363745999048869103240317910609525588203910839798384934002816 (-77344738369029100940318577/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399056224503594104197156554823039117492820831033294887120779373782428718751023882563104962372441694163481276353301312488704249780988775126707356538584305368703157146958311133270169901787712673860833966731602932932587790352432314794009784031035649 (-77219207316349407538933803/19724331250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3404832183630625238862982389354616630125665401530859011713450016190348253186038075969725491013561851049113125952480142983325641316979925692219886489580930985773930610485576709055937308307660478417181912777622566714357454593262917801651272722133120 (-38675212623446136429141363/9862165625000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3385955529662838302942545303534963458283095435488885099011653849501079344268331713958299143865121556049928927436909214948687197206143974503519828990817335479050845276437245487474757200384932802031251058002309047558148011194262954342801421140934914 (-76921588322695286293431303/19724331250000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3407946094276917276677707871253916960718694939252555987296398346731160951584573964134325756367213342009683703692427316432479371475848353119179565665051048923270596037017510988662745152303781000468899630755902203651116358348648383366057472309772546 (-309684662265104590088301111/78897325000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3404583174966647131917597049906864753145249278432604199694684494026767768689411909496401189952915424738942507710765959391777268613371280036179792988170435703433237525903787906846150914457809466885193722534023492057550165379462150619968273364840578 (-77344767428298788178666303/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3397764166472566409093985490715856330568142048557460856743732305311478799668567260199607908503576081473997188735894997810720440192848386124931715824200159682424019663250571227651802406246769917505038472612616594049884310910974487749930749812023426 (-38594928529254724383244089/9862165625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3399526111145661219358297148839075834309726148797896951732039527865269602054482358401432155610043111401405235648400182081231706013487581875458540856459947207411097539870367535441623836441997349347549940233221497363364734594130371948832738134356098 (-77229881732145708397039827/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394582117053788374748975481303338611107505507252813763231495371922671391741655616760582057907804794520425743958078173340684689436710817827191405574401935220070113269085564077993645501784652597727920307378051613937558966276854444803654279517028482 (-38558782357646660561377839/9862165625000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3373137131464362159051556156407411713893477401199571146040452968159305492691441922839861751276117645924887613701308009051371203036947558379170460841540767286143937598928486955192244557178175398791866468089346848954063903013342227178656943109283970 (-38315190809824185811346589/9862165625000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3393762680592623355542847571807083359660892779490092723978924581921694486593337384615139849460100157863710847881790436805516664759177064799438715119035035593706976927683639709167507168159328272988555542701223044806218208686881833324582448720744578 (-308395795608530751224947707/78897325000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3409299675159860681881338604271889019537370510303785052014172171807879567633523078295998760058831946025047040719351716112410380199047667913364552571608685279573306696177089145247106460628634385303675354908495785181404688884922845486961864600633604 (-309807667777538141287780593/78897325000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3408889592272238459398309314339193040549549682478854067441563361737787261656038838151460191100630531331642791881078258036540982784729367707547138841623274261837065330110576066680912976846330010614639827210560332315983010169203050816908164793024772 (-309770398858304682850450593/78897325000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3364745591582171692306677393108498964256925576293500269029506068824867425129005664227892131083252803606254668648387237652330210994934460171316401825348761832205156714303107197557542026809230078696177675787351177570618033042108788896143113394462849 (-305758978984036866414854487/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3273791139789895652229061844619179198951380584839101014438276098008384617861647089166557785608761449302477715668848444870110103187974162537571192725847522872912306384343598374060639980557325722992704764783966169444614984834360781071755966121853057 (-6197418158519548525100833419/1577946500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 746 30 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3329236044456330850134589060898434306923793176817309331874962880505821038434283526920525871370007902344289920765837023100181044403856793636602681225089168575922204878406420495276131161954046818821763039805352183949735180082681488591694728572145794 (-30253217525230252529913129/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319894468799042554514391545800075698164789887857254163613139772623927711897476245163578236197249157349544021162591055729207742557431845377543870099876701896322200284061460302763758038002264841425164995481845503578329735938153763787265931921109121 (-37710412175781575696338773/9862165625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3343776170865852774777991813865454922662779205088623675276996696190555009598989945461267697164750789436421542460495234921296589988517280276079553596281383804626663650636349376668120721108952035129674471786548781094143040364275835853664989816631425 (-303853456043794817242320777/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2603257509845488272636932810157337657180705674974683685961731328124104278485949023602685939391816730685739003541394581389359870421045155926251302069596301931533086771023697708470598568680205098278421516298875571139349580367969363391175168782422145 (-6162797816430036296407254087/1577946500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3383237975171331852476150495752040058119426428241264989012465334819798925998111557743078872132154570308889802825570775936685973010828893667934537414283294145267550344380201077980433527053996608815210661475179197076745121958145579945870825246343428 (-307439404698550461091998093/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3284185740788951142924352716697788382185623331546542765786720081985368550525379588631322648745544507092600041214368934428832240101560293269601921068674863409976523629522075089550649359087411373699882030040388458285688356906776949804057811119718529 (-303156076927146703990116987/78897325000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3337647406053300632907119612787571439595086924636064883471538087986693126534993821519153718882098340862026034999302303182165318291389924078297688432876124271689818251659824185851960832152352344909989277590083883207282431100824908788616081573069060 (-303296527985944984771416987/78897325000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3388684805273465402685482970593066442008315682619895764776687197979047229923002339791138993448423478475607993585888121134223586628662579666822724362517332222813201628012530113119349217988879137544552610861686842661293694204743974568066628460474628 (-6158687270368626139906324683/1577946500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3328638944601411757953935443252083994239590908508804044969979670057410611444163353320772397371280798709665029148662488979300670231980679320757271151816771067002655427155385516577424037842847422921920239364514717211391656515095885379678586114261121 (-37809740211297751883293059/9862165625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672178393539979542779871468161471769961709820218249551840302225617087594495256909819894847763432541515072088307073400808025495491586599693991638777329185821969454864752403789162033402007972308498191888854399722470159425134243952735927919236284679 (-309255452075953174338661779/78897325000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3316965178802361137452897739505657403576219128522116212703905972518608382943509156301969306018697395980219733815172644959732569717649454777141768475785509333913094681201261059876018915100806707315635855063346837805718322660573331809855107227136129 (-301417103494376704156640961/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2490553062897344722939039328756438522669904857364930827650970396095292866588875830675641569894746483273894503977709341829200311568617737465328471773445749896880678295287223157846861427285190101152167173824020437593174634848698678041105323307614337 (-6159846814554165022295997759/1577946500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 746 30 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 746 30 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3369834094049331783435975781812311793276035341131734968740753940926037229246430520261266365055339535560943003862603879966924251360819852594741772088296994109923913785994081971063802986081261183698594704507563716134455068665377438363367016344240388 (-306221373072388245886932927/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3287636542445691916121994949983352181323849005838480393578605172285999625706202424430784285462447937283605216729346322863041940862689697024998056803075166273466199439032696697908682044660640021824207253848847439779110588396749131325933388170186881 (-74687994724983133930345281/19724331250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312049732147278887524494227479657735431844859569888333716138818056091706531997879398248925161258909715056946624988874603984624301076379135013605298210106637223472303198025476919230550591750907830582524840611770969750632315152452062311323706863745 (-75242607476886373243574031/19724331250000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3255691413691264631871100228672269959626745251446977282342655488948116162301511792361480914941987420631439641492917929640676722908871927831885294029840552936261050462701882970577877695007990001682209066810275134606435911118409369429701774043955460 (-310013618977744118433438513/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106087946062897658647182158994593841704813969081609425801052462931976529277169227949163303176852337711955992646643320825132823718571600981104918832411547376163888833633283300899081479391238487481888753490981726859920025152921384856104415995383937 (-1231036051830918255853046169/315589300000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 746 30 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3404052651068331070159046292546045075933038245441012192348032999704962028641236002808058864721554102624511003295213337560847046728498887324562335630772770984522736082520214080795707711945987484309207262749903531143807487379222988638141278480154885 (-309330861679093089657363093/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318594596688601635702506015305186144279971357687318050066606428114095333609894137200219351732504466803653070458897340387650837565080662266762813367477552236700388846791632124939662788012207952614787159785446030086246190968742423075245073180573957 (-301565175262805926982865777/78897325000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3402370045348216050088178158127488906139933802149899529824321244465821355133100202109556151539019030401489955919764861763789817399244061721792747330789892136584981745242357545338235463369958489028402043453820057963870263117097028530567540912603408 (-309177961921412431860803277/78897325000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3371902611104750271961564031520686154326881509014908431828929322548353288636929564222581978026790050141454260953906308945879616965189755072431227908616065650906509989209643731978587484581469814376811963335870422232922474848893995224808891780137089 (-1915058412654556207595487/493108281250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1321580274943548835601625555656669580893160679855751706177641125417570830568386079416413930655868568882307304129347801085640880258641140906733151621134491120030555833277720689359193229682332715362045297355531529510561612820877753638574975359303953 (-385338853022753303972346987/98621656250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2767353073341915047620146068962707934282578850776983076278389401409106735975159535264662296011607964327548847751258989632511085460990494312288780839423014712752653724537986736683937945758748473148274199041118424133851038301040306160465955841556741 (-307699087426818156087658461/78897325000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3402593423831717461219080026254087111229662973182014917131704872279791822691489848654788452641712716008636098874878490141962732913621054963408160082339260037125135545918343096280177635172819724195691849197049996593955104271536317557036292973764876 (-618396517453750640951927853/157794650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3049964544880985475445327862452771407507614853413067775557585619484592850768940444291595880290715296284011965938769865540988729345532910824542190323197821446623831609684479011836607524766284103417222073334890866913591307602540526167629428496289921 (-6194915204496231584939263773/1577946500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1941064393844701379555622010966333965831034239755943409117590488251981503532925602057815778868456287038124524637001021330812118170399114431302455813612963012208428377905461444560717200032294725576221089092919563525734394323950041179920763415736594 (-6169487205443806566380119491/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1493271905037869955889403774014734638605537482061006586006684138568552915315807213181331842916655097378820681384766673844166660359684052402007198542298146854239399647447987369058812352168671100832782282299688439187161043537327247154370967228702995 (-6159537174954226707595083537/1577946500000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3364731135535256097860430278251928717068128608838351453429277522618165238222972514202801331169095667894394454391377605461130455147386785834888553377514815359861325353516452905590785371756690994564056442826862191745618081786644785190762291706331404 (-1528788302174915954663536179/394486625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313307564510475234293228306790389622585332109544302092573928701678891910443058453698561523869220192589693327320109411964505651362229246885076411942834635488282306005141271966502648554798944823621604720393674821152384325834053936039913528495120513 (-75271183204097313636080379/19724331250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672718711084493518720418194306414147389597038616957000810874980764229696403004111953422485765024299237367723395909441505396552873354266233191987942243739130585184852273252878315856925888219657037052939485037509454683191985565023898496072805769345 (-49798239828586214724078987/12725375000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2688861270759348510623045350519026627053225576516669458885375347246782565311657197897665847078523542788256671758891747565153116726293290686014297125271523751135879250801344058645761620225271778316866235077328453525074230190652658230892049358569733 (-30737727634857065717949/7889732500000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3376059414836503879757420358037009893624296208834693086665324250356333402638430389892704542986861637925379276141796794854668510636548861550731024522830569516158597384684306095534090265824961423152995073503730837264946952109720429956050548358553861 (-61357415297709533889369369/15779465000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682306326055582478165116625284852567645228840633794723971752223826664010246153383626623388295821587747899039745240814045743274391845272087335092203633733842301569059118126967081088482679896384604242931875778806164881354287221587718338538586157317 (-6198832589664083024777200431/1577946500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328285175179429264114565457726304097198868909666410902291214815583617746568928929804291777428234945836579397686653369779938486734864150318391147649335176231545040806566017451608918381889248181878438013367293454947629607829823212814858161148854533 (-24651022725331010607609/6311786000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3373747932005187250697899854472597860096288043359328022327331938453350422400351698764138949860946452690305638386363062002170217601577325374937739931973031884603492313199836457201364215715491367839509660653404527526784027606745876976938003314827532 (-6131540710940274558095989773/1577946500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3017799736307312758854255381386874731764085336513910094821242391727926596558129417236277193154604066864655808712720508564842832550128837638489147463761268375791150477426171819343265023909030405406971095396621049625822302748974937453046860802752778 (-6150216786103692044010578127/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2170514182628107723553366610674916097996489852499604043434316614769817607231387248393105351717384195727664579912291547250223523345554920457099620591407667129066704205951932914015266850809842338487224587247303178102789715784676821690196814029926667 (-3083151606582338412319711287/788973250000000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3311977530053498183823584160059702400505246563216359839467130218012390611477157714394036348473215737894884702958560280185077818245516328058371065745524009884776468358738631111453622946062263427146304851183096513843970886568802999916432696532455692 (-6019277417146071685802993463/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3402002731521917394165562526133467015008680187838104669660354707723393623256839954704778210177181794793653378827638196716459081509063204956374237492987280657609467440662158096411582018503060264607575935514910550939036842269034584999309030854914316 (-309144582779752941893206797/78897325000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree35 packedTree40

private theorem packedTree41OK : packedTree41.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3373994882961586049278878439628705915183631282191188911528398649744584801732221221565949074396891268915053435738777902074045587541619476703547283930742525213005727747495729590191381844749472229364607625355196131168119706412033986970439445028966531 (-30659947521826074452508129/7889732500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3370917307784566995056166660859986844302799763648555014031040396145995748263869280138542477159207803464930175622371241844393439132685707286480244911554497184880978871603059011260433198760273183956423112079639234582174715364523274745781603150184579 (-30631981122744898819316379/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3401806936738745411252000194142451888277262185163410575081448821840739236339807528836235081008060238539511563965804615134939143357402558498020932304371942107784735449181165088414337083213386602076471391865238160365852946192514663531183640704680213 (-96740417630711501911229151/24655414062500000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 746 30 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3130886213597984022624060417621555840878432484340327150768267380698372788049716575699383175258371694750530270037020551319835866392416782894096759005849690632452034336429170586651027543008571014889139344129374550872365221277215070147308168388198678 (-154218678555234970843984413/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1964247569305804363600075843156707026264477116018935664980636202092553904891411915817678800794422149637589514480608747278784927938170942621290761186664472726263638773341738039664345989314869404230710025602056401694667037130681434411758880190284055 (-237829894298097658538636991/60690250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2356955330413301667067037418605324049079765615550216550299905048427019385232065710144898482759906947660657450407482041727261485921176795114895736123124728151419303288029927517056634221708381727103408109294679148467597831962721352419330845136019734 (-123742948929928759007618199/31558930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1293975841256406788133216523673481485128858860604662252414627128322315928210220435092200762125198439622586185631354844658769397123634084106470083760323410781773088274947435489267421318735854266866509715208068602849171114641899573436175238327091479 (-6194537528455346092935449907/1577946500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2830716088865806726637687800038414267460944949371637897883930004240986939420805424806743199441474840930916853132631398963689300275275949336066203156834923700429584677240215591398189996608347512757195907636456988179193744672076866569549026434457880 (-1502129875997462475421947/385240844726562500000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1899400946617528354208790596568461349177837725492762388627209742553205012451315344916210792206224944683757633435581361543400956372046723639984903132700993636528741727737108899997050723426875968959247030661809884452932899486219599721561723497693464 (-771695281213528015916328801/197243312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2297324032701066802410807053888236592339577910782890410682558067132891207712215135914665102430528510143946247544191792889074659889098910137286423898992375760338508229506526048337051242863513773293141512598966564714616603792958932514445526531490072 (-3100115693017660958284596213/788973250000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1595693127665531682701604468907487608660511239898235854831780650313666837349693111093614604218503902937077405156802516204463286997606005749335777165075750361830764614695724552262642589310318745452044295630158272191477109036521473815227961977258265 (-617929320075745724246665287/157794650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1014552305742606010662594727598982779048777420043337803157488932339371906477215282000889562141705975253310789694347933384130358444939782509367673948207198072279383623103488053593425803540114535479584662871095361677701559385792890492267162605949209 (-3073540701833659124432563917/788973250000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree42 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3045177118893628811638004911819854360525723735457930854543675479624728095008005449094786722582507757947046294187466193146749831876588204892078642240267334661099817720309047624292068182748602453564314496742879004342319721842827855572188805345198211 (-305604933134339739886755039/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811765227190523105546851546002913581381856505779831816090891614580943819093114014275280831129673349000000759128985496248547932682222909374014742156102964444285097125352311731431200829032453919780595893996596851383375940902207576454706982984888451 (-61969890998401373995622349/15779465000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2221981460403741703539029762495117429391593530226485715367802521271804259882175443866773911968637065446506774115540002717529537879821833086847496245862287778927455546891575452381634585690698731754642960086739690013341693346910014808292816563912980 (-30805017880075824663987441/7889732500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2175093962478515037585242954064146818061426980102767505528195222433338439962416787693917983396824868891888344486029576926912814869323524142420993835730330518686494865431347376288379986779163306599033198936985701041098422775439280651891918384578837 (-309268945464674474599392519/78897325000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 3080217222175236133906883829558145576530606642827981653227108434959827815865886258361403754348318872138413448222651453080144805987892758546850351435924165035336172610293314887632198224344419035709795677495638664129246577619817462983623356710322437 (-774386759940855667889602431/197243312500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2640368969298033930198048059575140793997417898187687705144910870326394406618326010597717743036518777403300384518190176734557963660400020236491340623837179686178836273020566798209438869912040349982569866659661044935794194926874554831374921378619664 (-6194573167893157763634787569/1577946500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2220983732697290838765747787831759547950703367401922306235335973227226056829785207012050631623604278774396196269445756906984580976079237979372334242444617849665414985216480748093442856440461122021925340128581831177717989710851699769064779808264464 (-1238019730685651736243377667/315589300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2146752869478128268374913372803711736003378764437493622220171231925650045681219192877060673708286690090069214295766541102656541600471204735040028087832692527446092189702612512105322418427070111462867991161665248179457343782106144477815634499805456 (-49975514268155686904391141/12725375000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 746 30 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1900364995641706717271561283166772144559026710560414734764382069352895630806965132270727193336824919874804912010940065069367866850894389688977091617025557264525612828766961696942438238586150108293460595060577769071265686352798848606604693544501521 (-617566472271974193297966543/157794650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1755188047719517373142062224074147435786571428150908789942344685423411697604058194135075551250549070072652662829540759863851204862692991248010453819135042068995441761852552564001751389279126591008512939249634689679166594914781581152924284164198673 (-3099756854628595479389213403/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2154844218476182843347331554946990296157018124941618738547809824489862052699466795067167865140070746933084182043245507438673781102406966119078173300167684591797757112869102765253729829315965350798107398744191281005055704551221536227804426874802449 (-6157041013484332444060256001/1577946500000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 2487381145734872895909372991135412779493688693826739625345940018556292647569628397798063788671969074231223156936060747570129032089810273675944201319145110125851145914609577184522052492389515150353776675758499579940474963674570742159729645530038533 (-23672238178834568229783999/6069025000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 746 30 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2655894477168533487622132243545627011259896654260969541751572890805565743935140919223938936547563548072482945743797033719618064546029132687386463448702679698282893679801524339932299922093757744863600775225485687909830724554508789646773595338010900 (-3094092167469234504357847623/788973250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2325110925142514788133490021634537508339619497751560777581030800495169085529017450623676485697747446974176164147789037545041356211633487366321178135724659161886239674408032441870168320651444352198302879209090717246127132133735301854484556650897537 (-1523957129863095801603542487/394486625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1570185784517530374319498730881825608040682406284726256827178608462970813600712487833163520374018391463200080736578292437476119687206627588890655342428609175745776390070051398873495053765196558398449486442187881631348270117333802072586165798519063 (-1533243820959303724937546841/394486625000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 746 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2570725074882339789790673266972986586648114051975923801718126486749378501823857170915923603123558596431240914719869574291872696566960190076777425973715689218706483965669408471432138131381856800547673025949739116243276987295018480861068476159050008 (-1541266677937498942195095879/394486625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1483911054651361651904451602657195008492064256814608888178330470114226205805037102824887892393162201787705588249589075471645946079348693253203203914902376307592477186421066593857183752388371244327738379514345762642262426116990916965604781698421017 (-3098812713700321862605017393/788973250000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 746 30 4 :=
  .leaf (decodeClippedLeaf 16 1291325487847856970733178791946562293430576246644413743965782997980747659468613343635402090228810163923890464049379304800623493067570241862000276061468161039138245318681904161445328239251100362284585782577719181654346086674228241483135326162698501 (-9766226657767200748894827/2524714400000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree55 packedTree62

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree50 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3387102428145293622243397055309971364690480496114370120097570896571827678514038467698969106531805377990547394207940380392511999152168175779121220928602551181708130985871399986544620096098842676013111093736059344753983275598170576719852900433907996 (-153895287884888442555529413/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2030736841721462048853765958569663838674736171138005436712016258855127197597220497707226276289582958941346560502118078600661060895830464194109879686895437689111450892006771366221187388792069484774302441345830210282339862554581667878527599026167937 (-3054470636846197723048169763/788973250000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3389454856752737583595000354085805962121024748542887370183989505449953573093742313246925143684182643813835753381761888978154342152626300632572170227294285829795383441340542210575695119972386174744968964081996705606571149064982193766291995444494465 (-38500542897510901918736211/9862165625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2327779407215304408826370419891983170788484195488659322723983886698628900323963548749603133190081995276060535468256138054450142305279317901502432877017726041126351033245797742743866194272482205771926075475166765891638771119808707320138692710543644 (-6134912958513489086971648317/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1925950140973735884744363291057952839475671173155608473640942159343144544754022993829944820731573552962879942974521010867225225619615912447024724029621550837103023986972817450529662862967858604699976621499324324406109429115427249155506765440159873 (-74215138175961807206367513/19243250000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1866310299868008719103583555796184342545533169160053352809967516704282288099059618856238647155985383961972330909941665445575316143836241556768304678628232125299536534702650966846767288314873579031316212535048650368402418538062299376029668944847122 (-6145327837673729314591360863/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1542538764097585196828366580258800144203694830626818876592783163987561337067697620806077298440105978355482509454280129207410070023295334469053556350548415865602084336915160076345592748393712596550994407336306833861397923276700193503296149418111251 (-6144791836495749249500016447/1577946500000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1808271511540251853052281457602923579701436071298700112929082219262162094562045135231962983058035806981973761590548151805591714419119303880208059730738530037161060981562888414464570343753528029858184813207420063630775100922284014476042096718561554 (-96752837059935862621843479/24655414062500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527050439895712678624451582283121133105981500725664652017710655966642205692219504138544713874257567637833410740496207567268062980768224650358109773292347467214818354501352375732339253733609867640402113588821193173357177415940845163834420770742547 (-1229246671802266670191758909/315589300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315046350113405734237983164578586698548116754547167035008897461740596319177732476759728084801803530674163233505233390654033145313142444619828709043056221720756345351315125629889191420679684985606170901271984803205099429772029345117769187100258579 (-383523597376963247123199477/98621656250000000000000000:ℚ) true)))

private theorem packedTree69OK : packedTree69.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2197925816929186444311620982625297995162419329257141115608079887513417216241059219687882326983447937350548987272022691404122008989807587244798572599057560292890273010304919479806942957502151473529979470893958092444674622477578286902381713364005148 (-1560469291729945715309523/397667968750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1843872952239995816823948447275594732208686753364760454490163822851579166645034218773332206995038474189547943245629790283054289103652019151184095288112789250153725188421363762499286591713584330248885003408936484352482549376931860861568104633872668 (-309016375056120654803908191/78897325000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 907674401062230655230581276739197403559700284833168326347898523286314550796233559734066014747365108086214359270108519031779481010178935301268254776907572208474221261249129390230033091435090872796591173091589301057629179688261224597996618443841665 (-3082665410835331000060356459/788973250000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 950351646952515123353886869105213672307779989221673646495522766054859615406735021918562884619880638340199737227139385667107145109435728165151118646248713988721891220471502064565313888363748040142362685466152979493025178041909353592419486197965074 (-6188048235341846716591681623/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 891869487758834341810887029750683351971070413216405430070589316293444055195792302757465351365747645256833072438343041912818678517345568350329023095240736230629823844403127249815720015937747765815042976579736366508613214796881816235059535559217427 (-307370335972482999543377559/78897325000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1066610979095187831246941797704060830966729566943605827186506842661090748514603228130086839415297038116015366061192726590328868700025680338878764175377292400519272469326078658708524457644338763350993399777546096709938708474548717567965115850780946 (-6178718251888174002797962569/1577946500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152184134864678444969650389977211934174873331328668242166089231764705526151466965465794444710703505813714878502267604510920671984647562730686061508411033562941513978559196434499618093358147181363819572292261547702092826453316937792244659591745810 (-6141019192207315316149029459/1577946500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 797388047035535809790434753452967034943701470113620706087004987342703719711783017409900068864383939408667706707880948760041442772734350301826676511959887412059574684846577286110031145757057211325608718302367135370499671564049269513754082373308691 (-386462732312435041771205907/98621656250000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree71 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2887626862736358020128324825426244003738230659447046114193879787616975407009672271924116131572885487509690850863030338951444405394279621573470395583189405144184051524761021862912923835173180769615390867520170868648009480985489212914866655025635594 (-96299509730452878387965697/24655414062500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2714411278780947943421253271398005587682247320655413370383158874072373349649367425342389511184258542237739391386413116820447151617090980619408315209092409182429158395576227920962729223461510048348235353334872234319580728762606044329323333832655132 (-307421744002337953481571987/78897325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365073403562950296661142561057891722239074810863055716048987375711619278909040487161373182926734351191990444406928438075495572582777054635223439861243841566601541388543697040512840574452094743353566267509882825200192439051058014488504798769447041 (-762941518000449546251140047/197243312500000000000000000:ℚ) true)))

private theorem packedTree78OK : packedTree78.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2639253066663918959350960075926744867042599692411011555826784540284212072362619816747183675876906737632717781213560665627214196664299001460094450846519908094088634526856615091080174550332677861129756981027542907920661297033873579345273668129194251 (-1525479880196906081858864679/394486625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2254706720799884499835708470206894230517477160367247617575267782254200423907927681174383131370719921262595783436724379135402779111676599126334288927089245173228133960651578382272031739579246821071245364625744147694103510438432596826669812118626578 (-3069688234587069966667171917/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2358189434022012093441154180357818479231145847879859076930693297561648201864233529550990988874194790742328342890943081381431817129441226085962393596673805593028726579287555039329215499546917331880083818365273534767128230281635866169920027777155347 (-307593805689871566722279487/78897325000000000000000000:ℚ) true)))

private theorem packedTree79OK : packedTree79.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 746 30 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2303070194138601079204705383362771637372186536587342696708576896122335342375715188833023652542523977418846170626009353762454692774111844568251047467295999906842530563154261207547636824488154385094018476412620928328428271963663021974014930198675740 (-771395568968621430240925071/197243312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378051506847089077293888344971260275085764282819349957170268854100920479460294461455549949409394954672894549677324246671511485009062660734140142984508802783907927148045349672195494897918313709246499697169101817157875633054649022755063105353846914 (-3023346268053965758548331773/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1555960331085991657754248849306756510426079813039327458689055449083967579723409508619640852749647186753673978188369653516110898400927699011493915817632815597585932758148828438592622438063545182643155381724480711881304638639873657416212663462355072 (-1531586929136393505898137951/394486625000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 746 30 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2692185979221286581390892801551277057641132604944851955248867738637983814137192114483052976958467129512267635042763007152702591071039503829147420120722763836631330276340551489536882430400583622677040632267065273230176796524366414504727105309663516 (-122731384816112025060583443/31558930000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1865049081403733915827076206586981822807297774837614899432026654731223252683433429694516272126172269706828373879114518700797065131372356566420470163099804219031176495332707501168551585023355988422739974389433178052832820993983249040969009135440156 (-61432404717393880461639/15779465000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1528525228499740849971591854998894802874397066354186522208172568232648834309826049981147432386697410036797335829797575330456897285904171524572024929974191035669425954941502439763156911381240147581812473708879217392721175477069975740091082258391169 (-3073119329195335756818477813/788973250000000000000000000:ℚ) true))

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 746 30 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1799022037832317626559564511306101356684208791517507548981539098463898850201658311503864652402659743385852535157170303633196114508480613200121114389175743097374988049008535359273653183278009407446897812988189177877607813473435262046041615821865227 (-2421460653519079000415517/616385351562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1027406284049345199570857498865620274454788384849646400284623423897430749225863387361106707463244972266532295605135743673080595877297163085916347764356168902512632284661219415770919642268775424745758997042568074328106738909081746840677261057491211 (-616440677485514639292029049/157794650000000000000000000:ℚ) true))

private theorem packedTree83OK : packedTree83.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree82 packedTree83

private theorem packedTree84OK : packedTree84.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree81 packedTree84

private theorem packedTree85OK : packedTree85.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree80 packedTree85

private theorem packedTree86OK : packedTree86.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree77 packedTree86

private theorem packedTree87OK : packedTree87.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2846163169425926133640205686289994741962556717915273239401897688290503494712982301470602205609547730602658825066302565847743972255402046461324179751397358566183776971044391778074227634909167070762080395895653745810234001176903175177249230157955356 (-153016668868698041933696271/39448662500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757863134363495293015987603002737604515942204581536186183658581397518427050840077338771917793189177631030182618153558305299743916623545917599924565050768198019817799079817696461633607033938838306301359167156275806858248100063347377346055583522945 (-38012671281916030298897823/9862165625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2378790264612394407795226909401039052562295894849091989538440716785210853783240892977662861424296260746420011691535923418903919936896539323401598042810430381717511306761729098646376992273463383274996815735017225685310845682907915681128963148792074 (-1492893190039523959714509/384865000000000000000000:ℚ) true))

private theorem packedTree88OK : packedTree88.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2182245407957779166797126567764844110304973063354619237648672184537668711504547707679743982914320835549672055074247389068357375082746567236188283055481417131439868967655818387415632529953016270069979516236668394689114159572354116526135387726622849 (-3087215832457289008094947083/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1279345800839766519284734874936621774134770234878475433119565333281583710100451483649547269752575682858280239968403450746354336953723480515952398847430418495121514464146996370149136209833670862777747268012944111056675133224566115230932050772938881 (-154341899109830120575770837/39448662500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2111868839409341047658730468737328228267639884697921255434627383545054517424825870990401034665411316395680186231632352275435414597348925498361958006725418118203551313584524670849998409060753636864706288119305167634025425331450910649849457829961857 (-19064223461808199274942349/4931082812500000000000000:ℚ) true))

private theorem packedTree89OK : packedTree89.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree88 packedTree89

private theorem packedTree90OK : packedTree90.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 746 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2214696368119575441294170299154797319337725354949600236502756597302526595762283175363415562818198814799419977348534350750368730635465945087355423670899228805312973184043447041432358555447552662153132399702896628595706905635151680470422575571538049 (-307655922013632704402271987/78897325000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2056084204616936953285067412485398609038807801682975349871200982774555766770956214169793121730463064490571025512598643519677760456987449945689876090647607953061597579803602353241267664333671095288511615381002887004460275903267376258782213999661330 (-19162064975643233875126773/4931082812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835284497556583854057618504657974562285986517090779435202034098061644387947583246450845268874003929747602568633070546298282809809008613198863435792470393577091640162140519641417091430850550572175776593407090623607050339971650484482537161004970259 (-1532799984299605320201274683/394486625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330305580204423836839288947732369615962607382065984243532387794537154220290245084271253409859024196361870627424788874645666845306610097233917908381537755315903324374738887001259771002296463860033277897425497006055441288769762432981893544566034561 (-298497920072229049564664487/78897325000000000000000000:ℚ) true)))

private theorem packedTree91OK : packedTree91.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 746 30 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1929673497720420294432135131593993991784511122853574020135941014967481470428529820023268084788549647225898873601906095205202689648145337112179251630708228416620424808930996410320932760915051591304870005111682567774048327481192294729701229574066305 (-308149888957817801855598939/78897325000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1420009779290534354917424204886598420210061566897378199295221477236751713337682675642071897281132178674780606551305990254004454391225185086647669758317664315260718744342448482834512728513523158761414381219857369538343518746438019619065081058742546 (-75136940446905426623383179/19243250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1180148459002676187800590903008605123783850705172526381932391142738327201681662036502478954904303066625097025478000194228384304751187258122745937285284136308198377960539126660335439361350760987863966178321543703700952002542950430535165190580498707 (-614164092938447802194458749/157794650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1330305580204423836839288947732369615962607382065984243532387794537154220290245084271253409859024196361870627424788874645666852534626160311931636583421360947973310162823820414382536513145823153396404876784066582119649162361115827703252289148653697 (-298497920072229049564664487/78897325000000000000000000:ℚ) true)))

private theorem packedTree93OK : packedTree93.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2334245974680903392020034062071743625012735562834023001673487043230959910448079815793476238481269064528467046349310064021291025519048284535711582820779993011485540663200535928750480510641267092474596610832438479372720611898312692448428122711658625 (-3085275346548614900429259669/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1941224738754267030539461675486975232010349680776430583643434739259438415241830170093890765021416694834575293755160794211158877446722182305240348403119940699096162648427401184837986315975333910814383452615339376409914667490638859895717419743867009 (-1529214325757690306735746287/394486625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1975788599942550658198597723138405223367156413348423337071473519647797765676035328244730038747063566495095036336848233130526658872694603905385549703676906364413917553011222757616844960704396270635148753600136747828734808030397408374608124921622657 (-6037612429578590422650972699/1577946500000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 746 30 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2190448732713829255956973158906620078751747950377313275005564819710144775080743585136934061813337582657121096351773361438684510807560258964907964473413960766438452586448352069539213194767604513061743998274403007377033028973560989060824800568996114 (-3073776831529043473190179089/788973250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1799472337181988408321964519750514764680025218182889121045527556134573522712715788817261349678431535528363575299639814917967208993329315700606945309497320428390949895648271795070062424701900688975709905452690070720210237583161513633078282489528449 (-3066611595690929254347021777/788973250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 733725231331478266130622592788730732850284119237692369711402311770330194028645167985442405501845841539341775298692233407566908643821927134309639838528015826285524925828607889991336256413524661454899893084018395869088508673551214925146283289166091 (-61563833001131048472791607/15779465000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 353227151636142917356630060229061193051175460280500281895370843236347477569134671149559538156228725392994048055664030926285072133287644941471311124679167362184468316513638816463605760618337595249236956351663273129860320222137074369381420166414465 (-3027936991751051075086856379/788973250000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 746 30 4 :=
  .split 1 true packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 746 30 4 :=
  .split 1 false packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 746 30 4 :=
  .split 2 true packedTree87 packedTree98

private theorem packedTree99OK : packedTree99.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 746 30 4 :=
  .split 0 true packedTree64 packedTree99

private theorem packedTree100OK : packedTree100.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 746 30 4 :=
  .split 2 false packedTree41 packedTree100

private theorem packedTree101OK : packedTree101.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 746 30 4 :=
  .split 0 false packedTree28 packedTree101

private theorem packedTree102OK : packedTree102.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree101OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree102 from rfl]
  exact packedTree102OK

private theorem numeric310Signed330TailsG0S14Grouped4Support16 (p : ℝ) (hL : (101803/32000 : ℝ)≤p) (hU : p≤(51001/16000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101803/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (101803/32000:ℚ) (51001/16000:ℚ) (51001/35001:ℚ) supportGrid310SharedP51001D16000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51001D16000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S14Grouped4Support16 (p K : ℝ) (hL : (101803/32000 : ℝ)≤p) (hU : p≤(51001/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3684355875117/1577946500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((364476797717/315589300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12434362843979/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2434362843979/10000000000000:ℚ):ℚ):ℝ)=(12434362843979/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14124554433119/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2434362843979/10000000000000:ℚ):ℚ):ℝ)+(((84509579457/500000000000:ℚ):ℚ):ℝ)=(14124554433119/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101803/32000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12434362843979/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(101803/32000:ℚ)) ⟨12434362843979, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14124554433119/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101803/32000:ℚ)) ⟨14124554433119, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S14Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (101803/32000 : ℝ)≤p) (hU : p≤(51001/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((364476797717/315589300000:ℚ):ℝ) ((3684355875117/1577946500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S14Grouped4Support16

#print axioms solution
