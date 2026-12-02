-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G2S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:15:57.426724+00:00
-- url     : https://prove2.me/submissions/541439e2-4d2e-477c-9391-52d757168071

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

private def supportWords : Array ℕ := #[954225054303665215667850537231457820306991435296723962035995637414052584533934824348264663154119700928080475611160891221266662757073951368115916618863030865796897489710895773433053955893244022894750655976763417129569245734687785549420505105292138623078295534107680989157992002007082022806353152705945862073766556871702375898829754956439750770990290316065818583567451633475389501386930493863588825339755206177316063,
  438678258684399185770374422300276873998795030710692568633296464826063513107302543813182453852280021822332223184232417726479081447902489429031381183614568295545476936793810331331305383051288947031790666207147243544124755407396702880852468424022748273998080762028290002081288810292056878502324214313794022933867969401868450222165854009596771234151831759789196745761148459273187457802178411754285201977711092415392182,
  1018144614347707100991792909096062064427207465406811831439228433133450426614666606773479347181184000340013900233122276048869259181445266436649852002464627751574796532187200936394623547155142550281177625630888520861260186630609743430830772911581929482076218913410566670089236162199714024508915862807920680688016295112749466950993480644376055509848408757818932586414058380270822104373793880665110640812193462767598928,
  1094125400645640698915847193649348818637672965445464924381954467799073330490223798945586373768819639025865248234543218754734555519170218321436769603794097761787859281554517000899565389763073685616572066435127868793918080417429199071350969137658044382364169523676810057362804089606792305541850598785893445384489049167045118361533336321014962459564216366490258327174086070530958338476559367674028060026964697313111289,
  543673609566123478680848795747484830188336114207427690247762583408394503523387629449724691709289404938512788104899379011819070479759408871315541725912093478237532286889953717836144871957101896999824432294734701683134799282595312073049493646694817205953325723411414245916988088872039227589861607518363800872070171296486424835381683713326810552173076835075342013436407646578343638414323059880213842807405038807626644,
  903786417047992410259503681825201963245028077341600646040603081031733753134541750782047539931417714685557185266067125861176297200982463569143099888226215724448166722546814556261629577436829215365154602267539163382741372122941112163167045164949108765224329217266806041835457460035811713497977948273895443268582965737373960769604636819932079814263811416193265347823591901343022620458181606296579341239736309455824180,
  949279611358906949460386199950687657382829171973248403098193068836884265972439499425342983171049057051560660961962044637905855921608708104941971743710744566094946230842425782758383407280555879549803538262986572378645333900948602639603333438591242006101751355891004005614687709718578718589872944643472344080126137642809112446011222375464213892043232663145131723039374522894453745511697865956623075636865435931318800,
  689778722556880526162933223782521556419454803064579902321365615686378639023965383918288294524654849144431411267558321346471811404265739443716503579133193797247435917439168754385292770957603072636244678581190883292856768329947962181737332947289412546568991341658807953627782987477989157485685169912935922512454631101931965125141723833547381285963127103831623040208241611219964371748461511779854333105629938954361404,
  905936929331677686374353102127425992362741798767831379265059271748673310993663551405749047358789238928622066121386661554521899534025864653104117219268901411013431773571660265881388751564871306097190414601475542417059715899539574540395315629522244777378178032150726631167597651298927879956994491101599411474934002210099209696143886124912080948802524825658672667464571242865136349052855354854107337231228810565504552,
  1011192473624424396625914122259220021355694257438178463408033735147874182590651332682008341806688623538944379592647136335519284120612617859962064747683554021534243104886292844792804156097141554334201481012763676049473601096656307680881879343467004887645854315202003684339518947084099940074190404921637181906244896539885017558105947827921532495626089944129619585348537543520244860303762822715072054623096289374610354,
  660052367574623332479841234675691203600766370158004206452217462240511605350026714646126496741609673950075370056860900622331450167581748859485448878846535191282549844591880856245135003816923268060579907265016961081839667793785834196197832565962603023397255828184574516067467562183678086726511328814646846220405764713684683543994819998958580817515275047923897058503798435914492376446223173688943130192859901908130694,
  1120484000767406280874492586145076799768637157471754111510789213744656284496538768704200543299979903889592934006640045912065342383710440281803398026231066057856031064993155234891625976828364497390142785794454025844804671213992931004326268841268768949593542351453173536266572504343785704521147188190865464441612960352715377676168089098463759562928283644453138608331468707169261600032608779497817503751097024844325775,
  783471695457924254511286150612027808228140439233309657783014095033540172414606317711658436145822670109988896294218565171005624433000873312854015156211404058542320332576300525859799357922519329140121953011302322153713971250473882294130345701903627566238806184667530763004882261156510194976184000724554258087451455962015043086855425116285878436277731054629183128537379382744728076121190584326162606494541875492921728,
  1172046638357181659641245940083839385030689803786280602156404023669005742075242328856969150108632159959179022177874987879126243716936164518870713300751722770018943022819809752869814463734336610890800624991381783198462921585704435362285736816483431831494979802482879541529611493166074510137781290685813971663614008355716798306261871100650080218341066306864209360404210764691900110466362694747384071340474238047286812,
  673557049838229902733875053260071883002377629371381103279488005613111960901971913646198175464925104810063493658275502799002046908154140729771895067354803237678021986079946922014857202001673664212139714956156443752605760651156504835477464525566236032053039228691591771436187960257464026413498424307855439180655389578765860286441189653754221782722635336335780189256208998319082732651792040072412834392175992229954428,
  997546540552609603173516404309859537317745381795918048225219336638761086927618760227949654637186448111229220804933463172876905513678888796033117581102495545177133728465924843483507575882259574301889584212369668370779702196420159567156228391975135035927628501940264012147191379563356027735434693395808159669691610194642864908206304074791173220762488430862305683655691197856862328124934651677113879159586402865759811,
  998512118084783177981139228657389292337251496407735387286836069077620467972522994538592239010544058087777497999859141245388498982949768082493598112342078029227318790917537439543282939230739825384849427505682281034287067865416225922787776382541359052908994327975901469330276808680224363603931163648610804408610021107345002472773422980704867725012715112139824467027079005986913245000143901588068050273084306815889140,
  967830998067773276042645944429221372042986778922661154621874807479046470140695820304405535729376712325730659161321084598626981104956064006965690615744200569991987290804206645600297500058627111805726323442125552163870375729225239957764474635589006472844775862691359596788178579121289392596917843150294248998152158666290040294412310056540349502849295406748429023439045963835696666399741167809078272988605216281674813,
  588125743818312313417151124557984394988878530034072897278133714992499055422913404541376547932638340122854275750943943593105482459453557318749026628951302595871012432458026889983591668926118116728666412561737380276865568652338143625518461490466828623248798867887199154675598801147121529730681067372770568931158515163985381998522786611282643546470328068951674407199335095088039438396517988817041371735789997380047454,
  533447531956747951109763322042150346916678745826264043538043440902600633999150224058058571077384549828328938813464502439757605884834309642269510535067066739593414275027527232020846795883332932885461940039566833537660889309356800305153419517893002764066959982397892401265330042805392740321206537656138418666887049570686533088854713812632648030250940403097698912811457440486480163705635492518301607759050156845033813,
  1026828750223302452670613795117024886957081445479727705385377944898851152777759057086552816222706274459645205095152228474302177074971098401646011605426135323665975173077385367669911358441452437533635773667129905012140664793465371214069053473964929245029812123846858012094865806885082416981959315375565444858192821417895843373176341436803850614931635122271848709576105060675002292442436066014663334325572166393743758,
  491025854198311054770927906225640016407081812269772834912434102924344942744176997469985056720415875456188413683931192871050650315366426418793165321455781444092825863653305117229665868211789593973323831248276146975151406769679456794211242377998951121314965097476014222868755026720538777260121711144932665828525316141264626015356922988359361423441560024788695624821175535748045485444352562088195795875526288479570548,
  845803784600138443785168380263090429242984741414755212060789871576692855361822560900618955490784878633481750093782521765376720181842560815617115064221315553282048994718838486822972447982766663871653625887810697849669220287168572281944754579260251204477622727693044558985865097848131790115038592753499709467263458211718194412690701556467060261307967517432563927490882808194472431554534480360464160645363700629278304,
  830537679707597235440137386757450178081624060434220710867522579198036390945367622311643547669199455927581267557012241905452311796750591900219364146999823194499662282108113310989494296556797522015961565330018098305785073621871968594937367621503846332219574052555941077472327377587803125448629659527174472424178685760896004786916714462367458070601794593758417850070172113219100790814985547460920054228028054742187982,
  1030301018569519603845503881927517560501832092033950970003634744219941335328834058965736975007952785356801639152291529255903571908856958314273807497971665082653535041823225178612858468174624767230594704000865978149481868433065605698767093168470233637408619158564092831831499063795415687329106366178517045649428717891243687827320889548449168404929707420040824462379241188139583655548633404215650241940940498748906569,
  1078182770993132202529550957209043700465619740923539825162748862163815297527817134766941006986629472723029685692348614480632305579259351825464389687638279590333232074483533987789102897018654434335904630931491250275033239625631223238867873180707699139766432287276416297089278607334723856641034381597579410053221031283670167151184496161847357855202977771686010811762864902416265455322925598024438719493503794355631015,
  745574011778497836769375400086317596067695962691393910676001492124149113412050875620622814668099847054752089100892950264264375117144417594395585844667780426225745567299410150770593138761741304845232586657674400008163656826468777117147132296670320500432461670875593091164053503982501844070574209612494749047585506153867079724336155707456439374853381414384195877454484893809197524177016977991201653340571583416027323,
  767161515252804719766677179985517357982965686887112316336806433305922453882539337215383853874994520870742626450889454794383570556009247099147866886827336231134956647085873713405673864426448796792559619942509567636341490092754570806459117812118521536862660926662858493472173904116307451173739634959481932710065783811343653549400484195460639990601559842135470478344948346832642070702171522338194353836940130242557529,
  856366374178150521365455874684115460060588067832955991504253673827959148350000670413056846733957499901722093185790448094565300279419695040095132850538418737570190028777975686829722730930901881269621100681858980218367763945269724928921342252274605740619007368663440389679772059300036188327136179070297033545490061391422723974430856446870460296039617307394802454750627260135699109894044702383557050076254519050143261,
  842371334219367482295639498046814785446638013887052159065942947498880959646105339318907528194480620548473070745091911986176530652468089066286314625717089352276311858635894902034809986176204410191955976887147656732304584395581968112606456606495245800121891819704985195387208572394975678867134786495332508370674806468233323015989718803759573022997205339257713068155080267405198767892074597196733373384555717525967366,
  974685595753435790899940650817544122874663149883646522702248387176365266373041945062247867364604050199728900675492602298385850769635363594872730295270742740517985664394034835614948665174087998011843786727686575748487283639898935820578237029633191089208770784465867954109332634106927713461522068385911764482774329523644339083910975439966524297444578938635657912699595977993997641906165567437659539278508477972392786,
  1099843028744597813562766452051357618737171284989907915080551674315543335375260536032525814835177758709132916381798531760628974512466398331343300143228645363761648314989930554187522738400119133733855842858854173101267340479846837706961298575137865433991068796493927377390776385851924630733855311767303782169014049791415692596090042846518751639346188736898174713681423170318890992357862680518937959632638774139552959,
  733047016872435820852284271978426013713163645347465566793745034028028520555470402518486242913892721724255590021000442422370114911419631377416542390502664463031885643492269253739952087016936278969876406704344132371260629696772486975983601591371914282469800032791158107712110029268452400162554907553264255829631046012266211912706472915505586311472534339865898819312024304877960945596718098995562412225980072278814646,
  453439554578690169271107302175913135275520489334914007021063325754210894357856747579398665300343759907916221280698881008061218871837376054560754198115086468353402643203795920389768017614710668975584606538302996682567567074290726721345352902289497822344431572345854714093608379781383441611702748414812907545306753420245426094964500678574946131036495132350393149498888616007935601163905628643181819635907967740208038,
  1082640701051001146077585194726789923722136613591055764127410691137401145172364387264280263504689980760132171430392599441729679215990140228363245416612725680609936203197027099821771027933620962411864022759948523369892644171672077599353505274274252940928784524048146512701144585964083034515709703953560653722476837876858568455336254466020007752005315175667391717283369799798807960801073946389963156320332521526829832,
  714020632427582844762148999892787126312434834969223411691631951713987258646816899278622664804878986693377564567594994571702337423544419899264368031860114184639619372336042194955214917039220068554393718666512531500109764927575079093280224200507897959270774447176125298813579009071663110481410133627255513128895423398075055952390656351565730890924707545402650952580716325627580947341375876005459584936257305454388788,
  11034643107128912779742378859571948597697988057165619297798262550127053339178942948728129780071062410207427266422602514302098512958267346289229640691765985224410189782163410114934933]

private def model : ClippedChartReplay 64 583 39 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357298591572556575738812636045928959978618922986655850568526256228765818846965530654752895262658125994997762700915590660596461268210868355689170866840249409665918549417260419360550683589077446304811526828749246008889484934883123721859983449866496 (-104887664597937803632773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357298591572556575738812636045928959978618922986655850568526256228765818846965530654752895262658125994997762700915590660596461268210868355689170866840249409552443002130737913450900229979837276776614048248232038465338644828544181444387758607253760 (-52443832139673362866143/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344621862633847738008191713325484118715435104115800382422421752026518011933482686688042649836043275676227850966267499393175269871580786748034808200022860481441725398426444543750949193979003729522444367788429151478398479922184559796662502303285504 (-104491620478836725523657/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344621862633847738008191713325484118715435104115800382422421752026518011933482686688042649836043275676227850966267499393175269871580786748034808200022860482188160725777405630633367062073307922287324028230116079243995315915137827505470778038894848 (-26122905181141155613293/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312653916767533246988212733396224374781617292621272422908464280777402425260329914976142746236626188010721500979770752503393074884372091276843733934931433127923530314744140167472716066490417379002912415894116297136156536995349613232483759322120448 (-413971558898167895841/108500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3341436036410019728346177174062822424512420726916071814804582687837543228666866700351052941503680022151392469884786706625683207742338917035690045504853090038488674402086329532815420009141370644650359011723214901175204228438544786706557522095198336 (-20878418714947060794771/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3341436036410019728346177174062822424512420726916071814804582687837543228666866700351052941503680022151392469884786706625683207742338917035690045504853090039227764915726054953833047730878395931238495407701017964270960291956409651754662641032056960 (-52196046499439414928021/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356727694930604330356543105898599518633092191394834012290270712092870622584949285449594711910917733291196955625339620084681666359833428958970426455268725685018987575320607381783926924947181898825311648037320684646109455198331661012962086677201154 (-26217457307092070263689/6781250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3353503215060610240096215674824917186839078452553889946743750375154137691054711501766279037153587299065643910161479296388679323483754362291134325909025138244581091169374005069529295484789272790697063658535452193625015972362649314141608911458570368 (-5238454525021348702671/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347837017702408145206676101082608249739938751369694298058430707907933239637938826590908059045964662426447209633534246645284599532367518643158787672932660271121497495266020675383021091856537255789966296383515915273663725211238040109753916413571202 (-52296034385234169249273/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3318506740389062065454145856841626523379543018785641297454141621048130906574711349011344007194749029285452930275235608838548826776615032656786889613821450530158716788919586919987825573936430732308632760781011480164338145875370206048349575930466566 (-10367574029114962584627/2712500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357506914929721678000787605841953701604259087425307509229513514940815232872728146104000235173201559889061940662217814240417507679170887473883360186177248945212455441153446509847177205891308811667038918351061317932436539746295683949292747386863880 (-52447087444201007375511/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290271423977003370192388952183734494051127262036520282017876038680820650023995858200638559802975724551513603514533765942343990732573141981061664351413410348199406226380459634695714232774247087785352714688942421599961619694036580865536513622106242 (-102793624016980002218121/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357572683431451726568821590001273049301866770380327551775440523762140747888236998004295467383962427184507830432276593654468075844239915833276546828068235503665349200680295078255069546080746667803516488469244600882701922759418836550594053481513226 (-104896226802089329268139/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356683753757368511190093924060889637283876930749907188743836801859487274079891896006422532300466529305903108930987818206608818372725913110441865265073733220315256985255164596683049028294727016388207085078986033010838836439126337609999035287290122 (-104868458310430790854209/27125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296085359529984398427502791848266283801762664087727535413915486007028135808429301764942278874152805582640335778254797927072242998233924338269147992650999283380107463145047439653996226589935593459738327901345671754010810761360604735461955873874049 (-102975263237266774224999/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323451463795013354088389644220652443601239063520142540112530481585736611816360250516396826233540585773553341415512501561729649493565452779712071364853056614169766871933031795270102144504796028853095630450813868878944066056711200802666569624011015 (-20766044645287562395557/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2828294870312592906564009163992299590734178005901488529581264139612009792910651569929378119757385910213137355849354392750178072364223793640149570357346312628820464682454786461636439989965914758056306062012282526431576904558358019568799991906779399 (-41827467852573600061717/10850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2667138598834496628048572116354536113378960736593228987411065521388008611137165475541342968799245228910540186115696693968995218847038867627392691782156944539168167960927223919605876174267368258292592614827578164154653096171231778010090498720772226 (-29878565406326878895991/7750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3267975953984208328668254608173507004045791430326169826856460106144755042586061765879781065987329099997831706747451487065143157513572181522991775561826560811590488714609418979857844607424197819633724534420571021951448758093051248283697533036085514 (-102097075385328149220159/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217637993012349306188633967653260815830044503304422956447583648371103266373972700375545090079490634699438910397858357028420309156060231069807240022706424623567660159387277522581711097382548352718555967680609719800803915798523756129762988784103690 (-83904114476218183353053/21700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351749397030106364321710107299294882485171922472429050210794923312859270615676211963585619126934233565444107462467256088581801479801153306946324658270027159162628741703410877227840342482755025530736922563782077664854674490763366667785121453023361 (-104714299999575988354593/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357874411084540043128780072601768413077491958385182819313330590994271748541002678563005786257682794637171872655739210227558935893329892186668030689657186542162475004859393391036598839118677582718689670466064481454827059050817808340553856805323019 (-819575410993251635829/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312164781443177797136439465310418621151310167077403428276964315634156195032609557115755424568742602696655822397000553735335089308446639345179700664384682364856543398473524337104079204847883423750599001059721190149977813216936114807075455440863505 (-103477608560929074152571/27125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3354819757207133714652267108107704399952325084915131917052800212485643781121363185260328915407571642806681943232291444312865359065450790280548310599406955960445242485267390836072808757028331582415054300694496946695063724019534296511358833770447122 (-104810220052158612533229/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323164426611222734712727051295055617043798176521973305582411123745365766075308539560923082998482228488914228646044637854622529283579573216409082244686335566333807329610548576003794811305528350434448641294162634805373876569590275515630766656930061 (-51910628824688881522059/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1759409994826647696595883923014727195827260857312657681131897863443438355844224141669671856416247510082138258352582176060218392475874337463841451370402952535767901142335167651418849692614527455568069016432243202342526089221820845775745343730721043 (-418928741925311868362179/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2584646795047074841536544631344234998568819638837944715098825830126479181979411485571396009505373538521894734274700543259321663580736216838556202700379404090137342400459177578358068579598886887689835180018082305359938495876199333357167776477884545 (-1624070650812133619107/423828125000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314543413263587740821825905805805432307818325592196326564174439025141341676075174760882445004882992504758222032544717224850306806978918702073084628116863745945928458519680940386445294018318225446275835575925079543288651146369901517110579387040020 (-103551922485765200404197/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2336774923342298747449273272884629278944623733435449689757935578791162601357259053186464717737201603656599332248078886475640020373976186799395388313011191410039205408430305141247959013745779570298947418296553201501753867808281075015490636281880853 (-209802961415426840937169/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286255779915770949650697130463408722909941817892792176798769420172400817336316849260327440060238573715181573396361023562096690170887100222667516575901967637381072216253027223763388697820078175909477645373006975252922525618385361299963815846691093 (-208500923111172835091631/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2624018294641465535105707594834508026456740692267403160105499505664183742040945793477486397735120141191688143413027730827248340893716155731535825906850932740587847543181743777915147951214290500997888330039852069903727264751434978953776754470596881 (-2986659155754339232887/775000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3267915394868753442217939807538342520828928851356619530752511096758941766619900930025869973742784088882718319246265544471003949275976264516534943092843089598147276760180543857157582394651887128801709761305628463857547328777955441119191795229876491 (-204190367872987367927831/54250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306286223453446813823763852157703920723274434021464064870479677046607085131305300754188753096079714117421354077047211951880337111747543276453613773923664595975427072159127686851908209577352977720512151896828606972291025587454077261678857485308172 (-413175816999025320452367/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2725507011078847875147572062061566999769422220857224595919013515677045191083112077764857124278304407110584902854387846781615198652981461653156545156859185112141597461746032070167841319173271304511948168719551595510595124562489612652383675558392083 (-52034317217749432677431/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332968595769792288633672701511313353416868437815989257182582792928154559385628035620850669874749271168342164524702884093752856400447084517532660143191308944995603548153710505714406641363811657187220819293517406428276306975063009813336716041064718 (-8330204364624004237331/2170000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2785901666208990468108919707981347438292896045063380413487160043526867684282402008181608842247948451415140642589263647624695368993787935557634175147213909489200206422989421759347556091733178775123790886178635594599398312409378651505612963090346257 (-10415439326027902136629/2712500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3326475877185089415899810619748795970645964791439750723639521358955376728669735112872495274048077254006773209395096562025491542266062154238629650201280845888289207645947147059941943961787270128373610887455499437318896518937579688967396044540768387 (-25981177877179421055891/6781250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3316990522466591981874787930122171714869135557929251289509925702993834918804371799444598675079873231612811587257037262367498095044663781236673332572535323609170481387810311389360167162900267801521166864933173986616602081423569605203005141724512537 (-103628372378064643390647/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348281065788547669783219099477792547141252332627409543385496079904043575830108173516227431119471669741604835752483402823970398645994628356333704122535507334042885213369841114107068698687698892203700714481457420751672252425088732595260488631763225 (-104605942977519498467683/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2963968360898977447585320306891887991846557000112960212660208557370172260699729341345363749530793479066810653406246255884134882327759942641725284747223302453205434879012671634998907859918210848362490108566395080477105880940680763138094550097412366 (-20913967875318496774757/5425000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3047615189811444694096849714796272483657704058017705267527488194599906985969499545675798413899666950086033518313387173417737564873059239306284578333489061392151441042952971304157554458455255546854797894429779507355314803410686495778699225367658778 (-209429602506282457414341/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2236388200477674904300956775599886884903103103187313949763076711965304171564311381653533577468823740883301549736552045481338219360479394547311322603868162580694383335142218309058501505408100034516056819414443952842978146728783050447764483486904451 (-2969078155138910301551/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1410080454626691565952259148009918093064279944224884817058643047256057454905915878030992724159549854697927663750036495784218570021638005347314395680616888292146297450479020199166499478750424777738678173532421750895982338380593512986981337402937475 (-41503347341095172036703/10850000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2586291815045211652515107414150304557684930775869444914665565590069964348229417436839018525788721011494151486924750486602159680562382342339694153636440338686842810377590173321465835203266609738088230704408907990434898450068328234779019436631117955 (-419596908044364294525929/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2102320190647594125471343225517987768040959081928106128016206600480414559523051547997354358282553108635803354740705284574020536716977063885458626455072783845683447003012047825490909711788613891072038888375683163765723368149508747087093555538018435 (-208337469641890589321337/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142976284153087161750430241509132749257683860059955099148098688631977423030203630112546180148541054142871370774881558394017441130076695339922690564070579592553982031698137920603337853801065401041483904503663649158443901809169192185820936642138397 (-20791823849091315487457/5425000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3084685651394001125697570471486923402280583068683584181622877218732325101673661193393263891540557610162643699453056237075312115960408905275183195774744523434164994349139457826078806042862262189072834711875642860712372218487922578287026726165512476 (-418593348518318452078359/108500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2163315227546009733745398435371458487057257083383640909782086348754323799204801121121648458282281028057280184150396857035783746839609313543067302885993531005756073290321843531641083289366134814675949802455624735599338746880167274512512175783100700 (-209131410583252405574517/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2205893937894889637858947799556858743007992858678737496024331570710857448534960045631902591943417667608453157345700248445313164474277637141663409316358147382411614315677159944343935550270079059595402640082470533558697225554782657900127123228877087 (-418919416802822641191771/108500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1982137409231387880550380264872367001370075833097374637751615464689049620750607373841901532341560770889111848814782724558504816808031584845766666858596840441242416370302119899159207914535711029184607182146382811884831146647312307729760890040451358 (-419535204501715907169251/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1271786825072155835019301987885431839935905928874858673929893388992918094602764241107175457457182955416458694335967718157473405654706776694753338328106725034314411318260892205753039912511501288498717035236518084914465698370232389073069317654507806 (-418397243470999607068633/108500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2414191482550631907119982316260182699513863575519369176067128317686242782034986981279266499906539313582392921966252617060771290515730605417583676645342376064712826580389005269604201202952751571282029340963723508577847672778311369485451114213359896 (-1494822879883847292841/387500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2597290600664521624300023199312414449575798210786393225757464016219778008151232698270009759529583204467284457835228118413926261864360393858991960970750534755032491727510580207273689433596817079301445360121409982777044572448726280075401602305179932 (-14765827219917807136983/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2079424469121183164979526773849663842547799824137750166095552855789316481118587069413359676456467315186086879465818636389365430420597188919039356075140376348244459489909995580199200020672540651431772968211089308437194503504416553804024438323495200 (-417955301733762398608533/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1656684309618103709590974144402331344214705058444487551747674081416370498869902868811260824592119427667571404566316658761404888308961098112803607714407134461037498791100959002918546360556849109789116921103220241998065863528309820713908703137710359 (-50637365600738691076167/13562500000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3356222592837313248256211313716853558892496139927031580591046354709254556448034769156331533513330859258285269958621524956975069038943382921094321882819441236075587989071200801678052628930445686062681589110059068859329837226921100395120619633336609 (-26213512409687333955207/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2317565728201603663404015545337140016222468231700427183154492190604379143542907476568543455814439500539386053913786754960714972482248281571952268482072279573463218346861931467201451023334775385449764806327422049664806197786267038189025178104434978 (-207768200595958523780613/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3342265266517384154546848344303317162591780232176883382329996977878072355066805907864675580982151418441770214995292640011121502259468817337713494084066798928196181301301212251768116729821962166631629070428781518212396678636558025072772726285127956 (-208835998874149889947233/54250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332649807376651600201682323256820863451423009653678520708764861653167056797061442179938983504941140651286677680509303861502752505902891802258676697032382367562167644731463659427451481855221145580425119001948327693701404384393874667665023801733397 (-208235195698784072553081/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2213556840918699822886647757443908578175226203259157747650791763459361819185396183478362016107358333810507213724467447843040566749787389993116447562961788329572177369543651310655315754193835737445158200255411254248362442756980175433435103469809941 (-59732679590945338219/15500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2506421270243990003429619163189476546021021612832998158119851020128571561097852906105845211919883119234864675273124617198885762355682782613191843628845055655499725982234120455984429372202907772304098435992895027349003340096763313669366690077229347 (-104083834487730620816067/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1553068913327533679243184088872592808643227688167866876671498517463454289861132785107027778866801658463813482738090543090281522983960831610726063159521288666185873455413217374224697844805231675468128722378587078494900497734212687737875292925591843 (-20842965022775634415177/5425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1990173017796292299674202779983652245478935505926602998536275414880171284050044475563049642844580644122696166091113134099621702978062279156544953443311582910282784774366566490394015454499919805294343478750572989760482842077743678527664373470802212 (-208701202971770419621533/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 895035596455608753034466223499050952713463880515265064596395785291175678436762247010678610345729030242439759194958861535326091805118099739789536708057751711878861857503494367552239709992746985493786715793182437809807510632380009331970116765880612 (-415571811304139563160907/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2130597729135417488936171077658259363058256410701591808707986705672681551629496868213304210237878690674949539519098020320662515208909957064686551956458324943390966459269557546393418328146891215065370033743639855936446041109521093235682432272027939 (-14974473058019734931207/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445822132004977160546725921980000805483562072616265288762636407569669726705407524099279989366577661067199710574004169099265425545475844220294436489755699274776336023774705687122463246985706357248322760213846921741408688474348955494167514813956388 (-104170393234695610921423/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2764329753922957096890315529450693064043212515730688111752674501915790667623518050054723362030556111947407829036544784954255642054894851741607496091158241431926476733700664799520426284173979600722448167543713061265408384493920557761886200290660643 (-208603460616722200906731/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1735489196315838518129439472262187914500365343384848079393795576918658171389475654494176832353428308748260890730967297477171932489313252451699936606074075681412035802829040437726107653453142255578907602508757474255481514806333748389212213858152739 (-29792912340543592461861/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1816345799798253655840332359816308557900463454502920995802120377405157209123716268235620558958436280066898392556070943735955048945765659442695303759135813337555230532311871913802590138527287677086732839149622662707892547701185759288680780930269476 (-2097834450529349023861/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083878792252522430090661332486559776771271148468295737544707774449172607556504484524365450394225462212386512731581608728378999979055453289539456363332623763591342159400633522311957220559992049276061175384438030706440393654335747205222340027105572 (-41754468988980070239757/10850000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 882867538039789952272294844545498333768890638101486550624020214079848431911883718911793327150414258555964600536896135323883898274422866537313643884554393260871624688887915546424167658533062948700443482317467492193305723355637041583732794560839970 (-7493071928837730332459/1937500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2826820874465887373712934500990836860162335634572314997686256678660919233732632267974782856331405396558684972763898466690167042082587135374486328889498291648005216330746732403809059555568963995401615076421646687899343133480023921404525947730084116 (-103740688238223045798801/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2909710336754663326239497587976285481863097479744934339937876116665663580239342328104354830811975084837974138427648876915189568832241897510718783734277481986992669589111487686512019049797753556441055842801982249972506164806325789160120107542995073 (-208022218764254553004811/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808386222226042383904407180577523296363014527777005489895464965648587480997420334183408600275366488840310664776920588289128377547451394831089820291679076350501135303173714187059278740272359943460837562703605084547186862635200257245825131744399637 (-11938660561911039886579/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1987029465742091313742982190567296796533261800676165340030813902127787181832742468616315254382507316113175577732415957925809272946343375870414680138114195310631041694588149391006338543266948826311807762617298630981013805138039409521592975615148309 (-102334343838691219976741/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2250422365245170693116499729445187002831237801428658529274751810169282412286193933248935596983132832480896492442604920530377369385903966720801921194774154002533151145403159268647803917227562259519806631198494304263675313272209992235388322754769025 (-12931429147386025891243/3390625000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2218571318006882999002725404487427418564337920434484117494470287363996559564362919441345970593243930834873413640904440336320619173252634620706438197237642272412997756101013503942922693539561784354624617797044454640986674240484299821618155136442497 (-104769204588755481658913/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1365488524857710012206931489159973592610768277941618483476908073963289018368677844886881977707619057163937892987309068699879287268357713221648501171705509894066415857380222958237158702016092527321813804885998027116173633850063840920284764607553813 (-29668592206589435742389/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1201436459736684359592611419731217846687915839128231396356137162336438675994951806426934390900629534587474063740070813570713610023853256069141819029390182947895814726915455871312813821830710135088246102455049306579193971787111014622995848093843733 (-9986827070142763407221/2712500000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350819521579895837742247471238414345890228877805273656396064273599906676032727363557314245463847934418606684968482836181193751395936059884517670942155433232067793607460367104434247058487227611239478732858227987943334469038875097073210472818299150 (-52342622887814846014149/13562500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2500523515665833368952970866168208307799254739557431088768401971968217956350243040839597987910666024839619623214896217619352020178648546505527181651153780948737943311512952969468309226068974682423390443134144306122687236792174177176342847149945114 (-326931982039661233307/84765625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758833576235243185105852864497947817082531237046925227120926541686473284600471867088043345935598271119875151529943500802133616917722548519529250497722879632992629600319527135135982779289715882544476688299337708430189484983204348098286916894081309 (-104741063976495066539087/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2074570857881194292298271673131582626884006579866924772662320830493381043701775967108884011363288371846976719425799403436417277075400036654417971963950135115060114540906345674914239812962317424053824498051966378032349952466923883482365716348682518 (-52328366314755987194023/13562500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2492111607083304414311747469440558654355926413912578154172022904295346562522519042675112213224974143061424990746161966058622184598410769177928072831405985452124220778714291833746748761247049562304643944206365264188884214476071410416785717777772672 (-104646816438920111740639/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1981251266578961703680587596046659227066837017664376727196696830720483841123333377005159573059805759109700192511235592464453399685406878821166701274188604715967222857619078256945106875851088602764727771195914431576432081162753618009868021006495874 (-103814659065959235701107/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2526940860455403238783226179857995138572929635507662689750260406906943150269672409685919809676973647786029644497786459530005602457406807039403496501623319393480479249564449356147225063064797424923702318599548044810434144019588356303520948705075484 (-209489712884452912718307/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1969912698739820110572426911423185041513715585617389485251853783063383046071032561270202142135408024396842330674059566064107574217153618213125934189298292410023954779315180045150511729733444245159119061205997594431577690667034988408720292983230750 (-817240632555963473757/211914062500000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2866545935106808530562977652946478562725482922494202599881229459919133942614927343317793819392332373859979304292846384560506743199945200083429821290882675534973006649671943364182260317476062707945622966318760378555742534704453316107059160613908750 (-208366438170296262528793/54250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2696925348620249839427561827756808667230381170368355386725736309186933176395935925692501892258918293675631446662885407272025077475887585172718198695190685118354353846191270368630490667844970587596676503617134906493900459988409017741004017628078209 (-51618910420808252694287/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2044712999972777858473252966257112971739060617658123743763449006097005277403293128162933009138726804903395681514945330760363873691113801625228592667241633913490961241758959378731327927110933732875619776647459456927715623898869436792978266049093915 (-59776142751809635331167/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1328701636217070422878425329777599535891928460728780078629090823215464992656079869769688434320117564660240630263270184882918708470390961230220510305317806978458214489842010155144336569446243261032342041303583502890786852996092628505503234701738262 (-51030515394337969634821/13562500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2720269832727379650880962679272666631515193965312768616797699044362348301362109497678916730679830569359017093896140623592278560117743319141341453814726696324797899328128914183064272636716050782098159530046943805209008221317471408841850888143515932 (-207483994288507516743351/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2012901361741665188528485382564342275669834045106651959759545797084320002164161861110147806791731411869286367993068195011336635903930525054977551734107949061698722209639156816378857499858898314546082807616102339296953422457721263242808657079992608 (-6752665400806817963889/1750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1277527881311139798413662112643378301561109435297482372305307394001789360035343577946891156683405043561756515450060008587517776802981577548548413478252751966266246918819626140420817322028752435446930173500223706903904291093540676059692272289919255 (-58405185433646631122219/15500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3040573948898843756496671318938860681968243646464816345934101093775491110529736884135508220009573151751647581261783676484728702556078591849399487300587302405501482258632470527819986086916856848456001959308577382432175453221882275131994622273728785 (-208875199692099430530221/54250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3148553612729595774575872605584169383325978472990218241861561807873278302479360287078315111812946629840432411438205568994729026612649119095384329119527651828029912963420466420269149165535274997021746287526798622744841847155248819729771272761762081 (-13074077207540981069097/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2592626480850310208284324634645445660130712374737043236538532638185896928224191724245636480573777774448232424520998800492673485175771185709182140632849734982962638267491916901919885917601211709272045898121252159923699302153300301180417578710847778 (-41552413709050057514779/10850000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2131939927509348537372749619025951049520743198140003212233282341788887257637142175717382517132291648152618323061827581330100799976103210045127561914586054182436981275180718633426438917523421415009519704750635597577942947383593504991830775482282114 (-419556916393956784702407/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1199184416002773582628854416969840688672651904906768721137310816848708597134131471242861303686546102791830889543908978894888653856379615632770089525720780771955016900194198429147522933898356394882323846644026390826878931931777446550425560228180258 (-205579961297901968042829/54250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2333061386288743167402049143711330403880450485383993742480447375733971202670802322188962753773806370175136090942154125082841707882157757357245929482160113171940910893031323285150230297764834172961677762049534493216281755509061947041229727197589795 (-2096392636819609528521/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1605355210813431494889750014376467061667956675970520065410529918485492493882343059427458429871949838360473646061768577683331482432985566362484502307987138692235087499757627809237954605662285046321767021299821841793400182302982034659807979932918052 (-418107761484787944111699/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1254920916065990656648542091947436968978479755106230073617830092469749887336749671812476908036891063096261106298437695815724548291776990104578119325786279116971297296755369027670001439755834537170315896577372259136536461870361355014980909600252194 (-208681125966381587899117/54250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2550067097324513179627723248808467876693326548281604797923406056084547540096190102555217749604166940253585411822581720975702917091108708738579934952601659007467031435330999072639370388949833291623169619271783721364576330078126130901396817605935233 (-25752968990779193754219/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2455128559002454727515753963831369878321168308799406455513226771850255284658189925602759033663934436576611223079902379987244561860299807544284909644851878577814011332507057854695050478667856438097668430035245598368664865774047052080746498277634325 (-52247516443779593139101/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429637767005259759328144335057839996630482046538424795430698967012850128908116296022747391098849070494176748835063464655105862369400247079016265824299439229282939606614009318218692644440736655673887223694604043894248282546081335269068391263322385 (-25211912381038282332491/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2644461228733831393112567751650029353293360485783347028478669109426323326737582745564062038776616064605438315772358846693014393823024813922174491611023600729589629379750540640567922296960362218166097258643635932928099724843082028850692841031528577 (-103953695991063519336539/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955824356355056933303092537639137406476279048146299489288630634656886958318319076244794229538868313608652564994366380772774017467848310612070801958757223568376341673520074671632956962637004894700964679579584604779945466658819539720658835331916068 (-52312687302534678911153/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1267000310727397510911641964772512993184205452522082778651690950561550246339471840306755889643840093466308796843189350377262035569228007704805941891669850704067473932739759379297109516949982162214807118607685487936498041139110176926568254601810210 (-104333017364566099786757/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399517173700029154643195586831653090492965016133828104015901255928255526651449745489627074597088646203707356399825628968981467980927206418414076428226622487466027201315213104492949501928261143665262942394743132505706324640384812546279302653886737 (-1453246553900624556363/387500000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤583) (j : Fin n) :
    Fin 583 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough583 : ∀ j : Fin 7,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h583 : j.val<583
  · let offset : Fin 7 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough583 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 583 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357298591572556575738812636045928959978618922986655850568526256228765818846965530654752895262658125994997762700915590660596461268210868355689170866840249409665918549417260419360550683589077446304811526828749246008889484934883123721859983449866496 (-104887664597937803632773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357298591572556575738812636045928959978618922986655850568526256228765818846965530654752895262658125994997762700915590660596461268210868355689170866840249409552443002130737913450900229979837276776614048248232038465338644828544181444387758607253760 (-52443832139673362866143/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344621862633847738008191713325484118715435104115800382422421752026518011933482686688042649836043275676227850966267499393175269871580786748034808200022860481441725398426444543750949193979003729522444367788429151478398479922184559796662502303285504 (-104491620478836725523657/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344621862633847738008191713325484118715435104115800382422421752026518011933482686688042649836043275676227850966267499393175269871580786748034808200022860482188160725777405630633367062073307922287324028230116079243995315915137827505470778038894848 (-26122905181141155613293/6781250000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3312653916767533246988212733396224374781617292621272422908464280777402425260329914976142746236626188010721500979770752503393074884372091276843733934931433127923530314744140167472716066490417379002912415894116297136156536995349613232483759322120448 (-413971558898167895841/108500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 583 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3341436036410019728346177174062822424512420726916071814804582687837543228666866700351052941503680022151392469884786706625683207742338917035690045504853090038488674402086329532815420009141370644650359011723214901175204228438544786706557522095198336 (-20878418714947060794771/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3341436036410019728346177174062822424512420726916071814804582687837543228666866700351052941503680022151392469884786706625683207742338917035690045504853090039227764915726054953833047730878395931238495407701017964270960291956409651754662641032056960 (-52196046499439414928021/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356727694930604330356543105898599518633092191394834012290270712092870622584949285449594711910917733291196955625339620084681666359833428958970426455268725685018987575320607381783926924947181898825311648037320684646109455198331661012962086677201154 (-26217457307092070263689/6781250000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 583 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3353503215060610240096215674824917186839078452553889946743750375154137691054711501766279037153587299065643910161479296388679323483754362291134325909025138244581091169374005069529295484789272790697063658535452193625015972362649314141608911458570368 (-5238454525021348702671/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347837017702408145206676101082608249739938751369694298058430707907933239637938826590908059045964662426447209633534246645284599532367518643158787672932660271121497495266020675383021091856537255789966296383515915273663725211238040109753916413571202 (-52296034385234169249273/13562500000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3318506740389062065454145856841626523379543018785641297454141621048130906574711349011344007194749029285452930275235608838548826776615032656786889613821450530158716788919586919987825573936430732308632760781011480164338145875370206048349575930466566 (-10367574029114962584627/2712500000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 583 39 4 :=
  .split 0 false packedTree2 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3357506914929721678000787605841953701604259087425307509229513514940815232872728146104000235173201559889061940662217814240417507679170887473883360186177248945212455441153446509847177205891308811667038918351061317932436539746295683949292747386863880 (-52447087444201007375511/13562500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3290271423977003370192388952183734494051127262036520282017876038680820650023995858200638559802975724551513603514533765942343990732573141981061664351413410348199406226380459634695714232774247087785352714688942421599961619694036580865536513622106242 (-102793624016980002218121/27125000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3357572683431451726568821590001273049301866770380327551775440523762140747888236998004295467383962427184507830432276593654468075844239915833276546828068235503665349200680295078255069546080746667803516488469244600882701922759418836550594053481513226 (-104896226802089329268139/27125000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3356683753757368511190093924060889637283876930749907188743836801859487274079891896006422532300466529305903108930987818206608818372725913110441865265073733220315256985255164596683049028294727016388207085078986033010838836439126337609999035287290122 (-104868458310430790854209/27125000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296085359529984398427502791848266283801762664087727535413915486007028135808429301764942278874152805582640335778254797927072242998233924338269147992650999283380107463145047439653996226589935593459738327901345671754010810761360604735461955873874049 (-102975263237266774224999/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323451463795013354088389644220652443601239063520142540112530481585736611816360250516396826233540585773553341415512501561729649493565452779712071364853056614169766871933031795270102144504796028853095630450813868878944066056711200802666569624011015 (-20766044645287562395557/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2828294870312592906564009163992299590734178005901488529581264139612009792910651569929378119757385910213137355849354392750178072364223793640149570357346312628820464682454786461636439989965914758056306062012282526431576904558358019568799991906779399 (-41827467852573600061717/10850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2667138598834496628048572116354536113378960736593228987411065521388008611137165475541342968799245228910540186115696693968995218847038867627392691782156944539168167960927223919605876174267368258292592614827578164154653096171231778010090498720772226 (-29878565406326878895991/7750000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 583 39 4 :=
  .split 2 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 583 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3267975953984208328668254608173507004045791430326169826856460106144755042586061765879781065987329099997831706747451487065143157513572181522991775561826560811590488714609418979857844607424197819633724534420571021951448758093051248283697533036085514 (-102097075385328149220159/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217637993012349306188633967653260815830044503304422956447583648371103266373972700375545090079490634699438910397858357028420309156060231069807240022706424623567660159387277522581711097382548352718555967680609719800803915798523756129762988784103690 (-83904114476218183353053/21700000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3351749397030106364321710107299294882485171922472429050210794923312859270615676211963585619126934233565444107462467256088581801479801153306946324658270027159162628741703410877227840342482755025530736922563782077664854674490763366667785121453023361 (-104714299999575988354593/27125000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3357874411084540043128780072601768413077491958385182819313330590994271748541002678563005786257682794637171872655739210227558935893329892186668030689657186542162475004859393391036598839118677582718689670466064481454827059050817808340553856805323019 (-819575410993251635829/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312164781443177797136439465310418621151310167077403428276964315634156195032609557115755424568742602696655822397000553735335089308446639345179700664384682364856543398473524337104079204847883423750599001059721190149977813216936114807075455440863505 (-103477608560929074152571/27125000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3354819757207133714652267108107704399952325084915131917052800212485643781121363185260328915407571642806681943232291444312865359065450790280548310599406955960445242485267390836072808757028331582415054300694496946695063724019534296511358833770447122 (-104810220052158612533229/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3323164426611222734712727051295055617043798176521973305582411123745365766075308539560923082998482228488914228646044637854622529283579573216409082244686335566333807329610548576003794811305528350434448641294162634805373876569590275515630766656930061 (-51910628824688881522059/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1759409994826647696595883923014727195827260857312657681131897863443438355844224141669671856416247510082138258352582176060218392475874337463841451370402952535767901142335167651418849692614527455568069016432243202342526089221820845775745343730721043 (-418928741925311868362179/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2584646795047074841536544631344234998568819638837944715098825830126479181979411485571396009505373538521894734274700543259321663580736216838556202700379404090137342400459177578358068579598886887689835180018082305359938495876199333357167776477884545 (-1624070650812133619107/423828125000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314543413263587740821825905805805432307818325592196326564174439025141341676075174760882445004882992504758222032544717224850306806978918702073084628116863745945928458519680940386445294018318225446275835575925079543288651146369901517110579387040020 (-103551922485765200404197/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2336774923342298747449273272884629278944623733435449689757935578791162601357259053186464717737201603656599332248078886475640020373976186799395388313011191410039205408430305141247959013745779570298947418296553201501753867808281075015490636281880853 (-209802961415426840937169/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286255779915770949650697130463408722909941817892792176798769420172400817336316849260327440060238573715181573396361023562096690170887100222667516575901967637381072216253027223763388697820078175909477645373006975252922525618385361299963815846691093 (-208500923111172835091631/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2624018294641465535105707594834508026456740692267403160105499505664183742040945793477486397735120141191688143413027730827248340893716155731535825906850932740587847543181743777915147951214290500997888330039852069903727264751434978953776754470596881 (-2986659155754339232887/775000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree23 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 583 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3267915394868753442217939807538342520828928851356619530752511096758941766619900930025869973742784088882718319246265544471003949275976264516534943092843089598147276760180543857157582394651887128801709761305628463857547328777955441119191795229876491 (-204190367872987367927831/54250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306286223453446813823763852157703920723274434021464064870479677046607085131305300754188753096079714117421354077047211951880337111747543276453613773923664595975427072159127686851908209577352977720512151896828606972291025587454077261678857485308172 (-413175816999025320452367/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2725507011078847875147572062061566999769422220857224595919013515677045191083112077764857124278304407110584902854387846781615198652981461653156545156859185112141597461746032070167841319173271304511948168719551595510595124562489612652383675558392083 (-52034317217749432677431/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332968595769792288633672701511313353416868437815989257182582792928154559385628035620850669874749271168342164524702884093752856400447084517532660143191308944995603548153710505714406641363811657187220819293517406428276306975063009813336716041064718 (-8330204364624004237331/2170000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 2785901666208990468108919707981347438292896045063380413487160043526867684282402008181608842247948451415140642589263647624695368993787935557634175147213909489200206422989421759347556091733178775123790886178635594599398312409378651505612963090346257 (-10415439326027902136629/2712500000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3326475877185089415899810619748795970645964791439750723639521358955376728669735112872495274048077254006773209395096562025491542266062154238629650201280845888289207645947147059941943961787270128373610887455499437318896518937579688967396044540768387 (-25981177877179421055891/6781250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3316990522466591981874787930122171714869135557929251289509925702993834918804371799444598675079873231612811587257037262367498095044663781236673332572535323609170481387810311389360167162900267801521166864933173986616602081423569605203005141724512537 (-103628372378064643390647/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348281065788547669783219099477792547141252332627409543385496079904043575830108173516227431119471669741604835752483402823970398645994628356333704122535507334042885213369841114107068698687698892203700714481457420751672252425088732595260488631763225 (-104605942977519498467683/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2963968360898977447585320306891887991846557000112960212660208557370172260699729341345363749530793479066810653406246255884134882327759942641725284747223302453205434879012671634998907859918210848362490108566395080477105880940680763138094550097412366 (-20913967875318496774757/5425000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3047615189811444694096849714796272483657704058017705267527488194599906985969499545675798413899666950086033518313387173417737564873059239306284578333489061392151441042952971304157554458455255546854797894429779507355314803410686495778699225367658778 (-209429602506282457414341/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2236388200477674904300956775599886884903103103187313949763076711965304171564311381653533577468823740883301549736552045481338219360479394547311322603868162580694383335142218309058501505408100034516056819414443952842978146728783050447764483486904451 (-2969078155138910301551/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1410080454626691565952259148009918093064279944224884817058643047256057454905915878030992724159549854697927663750036495784218570021638005347314395680616888292146297450479020199166499478750424777738678173532421750895982338380593512986981337402937475 (-41503347341095172036703/10850000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2586291815045211652515107414150304557684930775869444914665565590069964348229417436839018525788721011494151486924750486602159680562382342339694153636440338686842810377590173321465835203266609738088230704408907990434898450068328234779019436631117955 (-419596908044364294525929/108500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2102320190647594125471343225517987768040959081928106128016206600480414559523051547997354358282553108635803354740705284574020536716977063885458626455072783845683447003012047825490909711788613891072038888375683163765723368149508747087093555538018435 (-208337469641890589321337/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1142976284153087161750430241509132749257683860059955099148098688631977423030203630112546180148541054142871370774881558394017441130076695339922690564070579592553982031698137920603337853801065401041483904503663649158443901809169192185820936642138397 (-20791823849091315487457/5425000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 583 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3084685651394001125697570471486923402280583068683584181622877218732325101673661193393263891540557610162643699453056237075312115960408905275183195774744523434164994349139457826078806042862262189072834711875642860712372218487922578287026726165512476 (-418593348518318452078359/108500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2163315227546009733745398435371458487057257083383640909782086348754323799204801121121648458282281028057280184150396857035783746839609313543067302885993531005756073290321843531641083289366134814675949802455624735599338746880167274512512175783100700 (-209131410583252405574517/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2205893937894889637858947799556858743007992858678737496024331570710857448534960045631902591943417667608453157345700248445313164474277637141663409316358147382411614315677159944343935550270079059595402640082470533558697225554782657900127123228877087 (-418919416802822641191771/108500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 583 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1982137409231387880550380264872367001370075833097374637751615464689049620750607373841901532341560770889111848814782724558504816808031584845766666858596840441242416370302119899159207914535711029184607182146382811884831146647312307729760890040451358 (-419535204501715907169251/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1271786825072155835019301987885431839935905928874858673929893388992918094602764241107175457457182955416458694335967718157473405654706776694753338328106725034314411318260892205753039912511501288498717035236518084914465698370232389073069317654507806 (-418397243470999607068633/108500000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 583 39 4 :=
  .split 0 false packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2414191482550631907119982316260182699513863575519369176067128317686242782034986981279266499906539313582392921966252617060771290515730605417583676645342376064712826580389005269604201202952751571282029340963723508577847672778311369485451114213359896 (-1494822879883847292841/387500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2597290600664521624300023199312414449575798210786393225757464016219778008151232698270009759529583204467284457835228118413926261864360393858991960970750534755032491727510580207273689433596817079301445360121409982777044572448726280075401602305179932 (-14765827219917807136983/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2079424469121183164979526773849663842547799824137750166095552855789316481118587069413359676456467315186086879465818636389365430420597188919039356075140376348244459489909995580199200020672540651431772968211089308437194503504416553804024438323495200 (-417955301733762398608533/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1656684309618103709590974144402331344214705058444487551747674081416370498869902868811260824592119427667571404566316658761404888308961098112803607714407134461037498791100959002918546360556849109789116921103220241998065863528309820713908703137710359 (-50637365600738691076167/13562500000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree32 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3356222592837313248256211313716853558892496139927031580591046354709254556448034769156331533513330859258285269958621524956975069038943382921094321882819441236075587989071200801678052628930445686062681589110059068859329837226921100395120619633336609 (-26213512409687333955207/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2317565728201603663404015545337140016222468231700427183154492190604379143542907476568543455814439500539386053913786754960714972482248281571952268482072279573463218346861931467201451023334775385449764806327422049664806197786267038189025178104434978 (-207768200595958523780613/54250000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3342265266517384154546848344303317162591780232176883382329996977878072355066805907864675580982151418441770214995292640011121502259468817337713494084066798928196181301301212251768116729821962166631629070428781518212396678636558025072772726285127956 (-208835998874149889947233/54250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332649807376651600201682323256820863451423009653678520708764861653167056797061442179938983504941140651286677680509303861502752505902891802258676697032382367562167644731463659427451481855221145580425119001948327693701404384393874667665023801733397 (-208235195698784072553081/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2213556840918699822886647757443908578175226203259157747650791763459361819185396183478362016107358333810507213724467447843040566749787389993116447562961788329572177369543651310655315754193835737445158200255411254248362442756980175433435103469809941 (-59732679590945338219/15500000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2506421270243990003429619163189476546021021612832998158119851020128571561097852906105845211919883119234864675273124617198885762355682782613191843628845055655499725982234120455984429372202907772304098435992895027349003340096763313669366690077229347 (-104083834487730620816067/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1553068913327533679243184088872592808643227688167866876671498517463454289861132785107027778866801658463813482738090543090281522983960831610726063159521288666185873455413217374224697844805231675468128722378587078494900497734212687737875292925591843 (-20842965022775634415177/5425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1990173017796292299674202779983652245478935505926602998536275414880171284050044475563049642844580644122696166091113134099621702978062279156544953443311582910282784774366566490394015454499919805294343478750572989760482842077743678527664373470802212 (-208701202971770419621533/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 895035596455608753034466223499050952713463880515265064596395785291175678436762247010678610345729030242439759194958861535326091805118099739789536708057751711878861857503494367552239709992746985493786715793182437809807510632380009331970116765880612 (-415571811304139563160907/108500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2130597729135417488936171077658259363058256410701591808707986705672681551629496868213304210237878690674949539519098020320662515208909957064686551956458324943390966459269557546393418328146891215065370033743639855936446041109521093235682432272027939 (-14974473058019734931207/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445822132004977160546725921980000805483562072616265288762636407569669726705407524099279989366577661067199710574004169099265425545475844220294436489755699274776336023774705687122463246985706357248322760213846921741408688474348955494167514813956388 (-104170393234695610921423/27125000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2764329753922957096890315529450693064043212515730688111752674501915790667623518050054723362030556111947407829036544784954255642054894851741607496091158241431926476733700664799520426284173979600722448167543713061265408384493920557761886200290660643 (-208603460616722200906731/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1735489196315838518129439472262187914500365343384848079393795576918658171389475654494176832353428308748260890730967297477171932489313252451699936606074075681412035802829040437726107653453142255578907602508757474255481514806333748389212213858152739 (-29792912340543592461861/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1816345799798253655840332359816308557900463454502920995802120377405157209123716268235620558958436280066898392556070943735955048945765659442695303759135813337555230532311871913802590138527287677086732839149622662707892547701185759288680780930269476 (-2097834450529349023861/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083878792252522430090661332486559776771271148468295737544707774449172607556504484524365450394225462212386512731581608728378999979055453289539456363332623763591342159400633522311957220559992049276061175384438030706440393654335747205222340027105572 (-41754468988980070239757/10850000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 882867538039789952272294844545498333768890638101486550624020214079848431911883718911793327150414258555964600536896135323883898274422866537313643884554393260871624688887915546424167658533062948700443482317467492193305723355637041583732794560839970 (-7493071928837730332459/1937500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree45 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2826820874465887373712934500990836860162335634572314997686256678660919233732632267974782856331405396558684972763898466690167042082587135374486328889498291648005216330746732403809059555568963995401615076421646687899343133480023921404525947730084116 (-103740688238223045798801/27125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2909710336754663326239497587976285481863097479744934339937876116665663580239342328104354830811975084837974138427648876915189568832241897510718783734277481986992669589111487686512019049797753556441055842801982249972506164806325789160120107542995073 (-208022218764254553004811/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808386222226042383904407180577523296363014527777005489895464965648587480997420334183408600275366488840310664776920588289128377547451394831089820291679076350501135303173714187059278740272359943460837562703605084547186862635200257245825131744399637 (-11938660561911039886579/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1987029465742091313742982190567296796533261800676165340030813902127787181832742468616315254382507316113175577732415957925809272946343375870414680138114195310631041694588149391006338543266948826311807762617298630981013805138039409521592975615148309 (-102334343838691219976741/27125000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 583 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2250422365245170693116499729445187002831237801428658529274751810169282412286193933248935596983132832480896492442604920530377369385903966720801921194774154002533151145403159268647803917227562259519806631198494304263675313272209992235388322754769025 (-12931429147386025891243/3390625000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2218571318006882999002725404487427418564337920434484117494470287363996559564362919441345970593243930834873413640904440336320619173252634620706438197237642272412997756101013503942922693539561784354624617797044454640986674240484299821618155136442497 (-104769204588755481658913/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1365488524857710012206931489159973592610768277941618483476908073963289018368677844886881977707619057163937892987309068699879287268357713221648501171705509894066415857380222958237158702016092527321813804885998027116173633850063840920284764607553813 (-29668592206589435742389/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1201436459736684359592611419731217846687915839128231396356137162336438675994951806426934390900629534587474063740070813570713610023853256069141819029390182947895814726915455871312813821830710135088246102455049306579193971787111014622995848093843733 (-9986827070142763407221/2712500000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree42 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 3350819521579895837742247471238414345890228877805273656396064273599906676032727363557314245463847934418606684968482836181193751395936059884517670942155433232067793607460367104434247058487227611239478732858227987943334469038875097073210472818299150 (-52342622887814846014149/13562500000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 583 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2500523515665833368952970866168208307799254739557431088768401971968217956350243040839597987910666024839619623214896217619352020178648546505527181651153780948737943311512952969468309226068974682423390443134144306122687236792174177176342847149945114 (-326931982039661233307/84765625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1758833576235243185105852864497947817082531237046925227120926541686473284600471867088043345935598271119875151529943500802133616917722548519529250497722879632992629600319527135135982779289715882544476688299337708430189484983204348098286916894081309 (-104741063976495066539087/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2074570857881194292298271673131582626884006579866924772662320830493381043701775967108884011363288371846976719425799403436417277075400036654417971963950135115060114540906345674914239812962317424053824498051966378032349952466923883482365716348682518 (-52328366314755987194023/13562500000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2492111607083304414311747469440558654355926413912578154172022904295346562522519042675112213224974143061424990746161966058622184598410769177928072831405985452124220778714291833746748761247049562304643944206365264188884214476071410416785717777772672 (-104646816438920111740639/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1981251266578961703680587596046659227066837017664376727196696830720483841123333377005159573059805759109700192511235592464453399685406878821166701274188604715967222857619078256945106875851088602764727771195914431576432081162753618009868021006495874 (-103814659065959235701107/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2526940860455403238783226179857995138572929635507662689750260406906943150269672409685919809676973647786029644497786459530005602457406807039403496501623319393480479249564449356147225063064797424923702318599548044810434144019588356303520948705075484 (-209489712884452912718307/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1969912698739820110572426911423185041513715585617389485251853783063383046071032561270202142135408024396842330674059566064107574217153618213125934189298292410023954779315180045150511729733444245159119061205997594431577690667034988408720292983230750 (-817240632555963473757/211914062500000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 583 39 4 :=
  .leaf (decodeClippedLeaf 16 2866545935106808530562977652946478562725482922494202599881229459919133942614927343317793819392332373859979304292846384560506743199945200083429821290882675534973006649671943364182260317476062707945622966318760378555742534704453316107059160613908750 (-208366438170296262528793/54250000000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2696925348620249839427561827756808667230381170368355386725736309186933176395935925692501892258918293675631446662885407272025077475887585172718198695190685118354353846191270368630490667844970587596676503617134906493900459988409017741004017628078209 (-51618910420808252694287/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2044712999972777858473252966257112971739060617658123743763449006097005277403293128162933009138726804903395681514945330760363873691113801625228592667241633913490961241758959378731327927110933732875619776647459456927715623898869436792978266049093915 (-59776142751809635331167/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1328701636217070422878425329777599535891928460728780078629090823215464992656079869769688434320117564660240630263270184882918708470390961230220510305317806978458214489842010155144336569446243261032342041303583502890786852996092628505503234701738262 (-51030515394337969634821/13562500000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2720269832727379650880962679272666631515193965312768616797699044362348301362109497678916730679830569359017093896140623592278560117743319141341453814726696324797899328128914183064272636716050782098159530046943805209008221317471408841850888143515932 (-207483994288507516743351/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2012901361741665188528485382564342275669834045106651959759545797084320002164161861110147806791731411869286367993068195011336635903930525054977551734107949061698722209639156816378857499858898314546082807616102339296953422457721263242808657079992608 (-6752665400806817963889/1750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1277527881311139798413662112643378301561109435297482372305307394001789360035343577946891156683405043561756515450060008587517776802981577548548413478252751966266246918819626140420817322028752435446930173500223706903904291093540676059692272289919255 (-58405185433646631122219/15500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3040573948898843756496671318938860681968243646464816345934101093775491110529736884135508220009573151751647581261783676484728702556078591849399487300587302405501482258632470527819986086916856848456001959308577382432175453221882275131994622273728785 (-208875199692099430530221/54250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3148553612729595774575872605584169383325978472990218241861561807873278302479360287078315111812946629840432411438205568994729026612649119095384329119527651828029912963420466420269149165535274997021746287526798622744841847155248819729771272761762081 (-13074077207540981069097/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2592626480850310208284324634645445660130712374737043236538532638185896928224191724245636480573777774448232424520998800492673485175771185709182140632849734982962638267491916901919885917601211709272045898121252159923699302153300301180417578710847778 (-41552413709050057514779/10850000000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2131939927509348537372749619025951049520743198140003212233282341788887257637142175717382517132291648152618323061827581330100799976103210045127561914586054182436981275180718633426438917523421415009519704750635597577942947383593504991830775482282114 (-419556916393956784702407/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1199184416002773582628854416969840688672651904906768721137310816848708597134131471242861303686546102791830889543908978894888653856379615632770089525720780771955016900194198429147522933898356394882323846644026390826878931931777446550425560228180258 (-205579961297901968042829/54250000000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 583 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2333061386288743167402049143711330403880450485383993742480447375733971202670802322188962753773806370175136090942154125082841707882157757357245929482160113171940910893031323285150230297764834172961677762049534493216281755509061947041229727197589795 (-2096392636819609528521/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1605355210813431494889750014376467061667956675970520065410529918485492493882343059427458429871949838360473646061768577683331482432985566362484502307987138692235087499757627809237954605662285046321767021299821841793400182302982034659807979932918052 (-418107761484787944111699/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1254920916065990656648542091947436968978479755106230073617830092469749887336749671812476908036891063096261106298437695815724548291776990104578119325786279116971297296755369027670001439755834537170315896577372259136536461870361355014980909600252194 (-208681125966381587899117/54250000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree70 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2550067097324513179627723248808467876693326548281604797923406056084547540096190102555217749604166940253585411822581720975702917091108708738579934952601659007467031435330999072639370388949833291623169619271783721364576330078126130901396817605935233 (-25752968990779193754219/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2455128559002454727515753963831369878321168308799406455513226771850255284658189925602759033663934436576611223079902379987244561860299807544284909644851878577814011332507057854695050478667856438097668430035245598368664865774047052080746498277634325 (-52247516443779593139101/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429637767005259759328144335057839996630482046538424795430698967012850128908116296022747391098849070494176748835063464655105862369400247079016265824299439229282939606614009318218692644440736655673887223694604043894248282546081335269068391263322385 (-25211912381038282332491/6781250000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 583 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2644461228733831393112567751650029353293360485783347028478669109426323326737582745564062038776616064605438315772358846693014393823024813922174491611023600729589629379750540640567922296960362218166097258643635932928099724843082028850692841031528577 (-103953695991063519336539/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955824356355056933303092537639137406476279048146299489288630634656886958318319076244794229538868313608652564994366380772774017467848310612070801958757223568376341673520074671632956962637004894700964679579584604779945466658819539720658835331916068 (-52312687302534678911153/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1267000310727397510911641964772512993184205452522082778651690950561550246339471840306755889643840093466308796843189350377262035569228007704805941891669850704067473932739759379297109516949982162214807118607685487936498041139110176926568254601810210 (-104333017364566099786757/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1399517173700029154643195586831653090492965016133828104015901255928255526651449745489627074597088646203707356399825628968981467980927206418414076428226622487466027201315213104492949501928261143665262942394743132505706324640384812546279302653886737 (-1453246553900624556363/387500000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 583 39 4 :=
  .split 1 false packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 583 39 4 :=
  .split 2 true packedTree74 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 583 39 4 :=
  .split 0 true packedTree69 packedTree78

private theorem packedTree79OK : packedTree79.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 583 39 4 :=
  .split 1 true packedTree58 packedTree79

private theorem packedTree80OK : packedTree80.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 583 39 4 :=
  .split 2 false packedTree31 packedTree80

private theorem packedTree81OK : packedTree81.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 583 39 4 :=
  .split 0 false packedTree22 packedTree81

private theorem packedTree82OK : packedTree82.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree81OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree82 from rfl]
  exact packedTree82OK

private theorem numeric310Signed330TailsG2S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG2S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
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
  apply numeric310Signed330TailsG2S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 2≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG2S2Grouped4Support16

#print axioms solution
