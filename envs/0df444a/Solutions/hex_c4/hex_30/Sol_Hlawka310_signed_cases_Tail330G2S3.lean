-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G2S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T19:36:26.826447+00:00
-- url     : https://prove2.me/submissions/09dcc492-7b34-4bf4-8a7d-2d3d799b60a5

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

private def supportWords : Array ℕ := #[823130973008833972803336488475748664494530782231303622880275614089510180563400959538007009326565138458476306174915426962845073390563939845458170070534735541806705254482540608628540759372609736965299739005356608857660205450644306782820428903150722254683362799478642534936312070857498038756761632711202656087850600605681116957784745313192431643767726072477304447326739649664906050797777096755125068724986613340872468,
  957636959926691459219448692398492517413009792298538214769106948316350542326323956278331579421964902384425685588039494332014183118790530524152719381269888919327825227557449283646264178721129992635446886759068989846761126991136748744764165867042023904884793545253359841537820858145659890409052573816206577210542626521801203287926423117680158218173313662919444302769090559017275761190880119210251506755121873488448878,
  457253655347941355578599112078172498318786866586759516301177953864912281141295836873223356080392876767525213702249018761985132173290765482796492593565927474506734070451541752243003757270384188886240160428729066480162479257667041399031211678047470870338539811078840671939311017550847718872025247866101912016898548950875335743857089042689698090169613189245508683480545443377887091097788434494034950061964140252961957,
  919812122634471208400861943935739288312463747072339522345247753663490705900633741127286583485733438954799147366415730331558696796454627110468001873640583813907668612553862652993667862023749630692085218324228059287976230595373626553116909667052658339124400962838404700550816948060030413055565211076755101461989828473044147660413971081659179924257124641692046569327874953320242800436781827664459572985761159068805329,
  874609835104356087912000690357822753966314807141429707847750864029925785331837198316433082411744444771778704680611833156461849044932532717505236398374405541228006146288787904482546047324804746029188034410279502407792778136827189417396303622371155090378600798070663331775325824627601858656698686495631906143574752294971449438947155744602915972178934572960334157577866862690492787674112201258584489250299418812619876,
  447286512814683302709456874746839769006223400712377247094269972120163663107291526932566368150952317062930403705248129615810602057447416584626442046729665661605521334886689516591952711948896946554489561084150642218415507804072675686872821586103763037434975234343425600580076622458090800816631646239384085370438667763836376015629125734901700337521241231470366218153162710158982915738940445454865984036598821572535869,
  968430315588758133809381827567021466923279664901585701357957330807105173432251724518430884354231951027052535077208528930878115881139224743327059989497883657673710333553037832870868232321518326034069855778242999832549451897680228815680428210187971056639717720041630126337079700544902253037649271829608782663192850754024101849992942493493339362865026301337560710191531345760856468875426207543553733083591338437475255,
  695187294763603824851066376830548905027301862754861580076201030093979434989442174096123770725576205293894918374156369158839158357247568362078644187706898530169257644623185807837009536150985990552222861760263840564289143526905046492774058549392903775810397248628429107427005194130289845175150163378288585571668283357647080508954762796982496814406238779974166284568107110495110454348867373767381974891048132838369593,
  807312411102541977591411636639504300637437428845609211509713412059160191911089855723439323215168989230448423993491427959856091748598220379923029955471337287705665577258993883008480447858454119259740573691023799984326740182198070443572156289730568358051893052999436748841156927782235111536623749560699362616743695339649634560639966318353446019819196090351505975994470381870950740299296396078396179269943760789288159,
  1094738228567763902491454393911747429926697649197553651573758711497193426401614651412821612798362105903728983460825038775705278923186094942896709533457995662090113936509424855794925111689964376382851091914539524952196805804221016407862234836563127639646749029788956422548227655173810289161692271081480757737174610723769437273172818306959170701997600744035235866662417155729630774368284245308983384560353370811452131,
  664485101763095673255552984500014185032576514748789256924482896692218137617078279594166206289099023328917526816915674500634511623255550108005961091806070244407223789735701117030433547205704818002161938914506593300516261703615115580590826443155793651137174062727630554131812157651295062025091241347203264266935567364975345562656054616116773005817966695893650144579708667710536617982392852316475509361573729375411051,
  642002520478856407216960793691505454289115583632005802474280116010393731030641095349246228120594932606833801733766443846031643843491965865506196852889147527840000857443114099526926771493633116621780612734953832294053081642530234686981191185980462200300002749365502598423418370925417729236516003621775339804382104104971792341780368254389111621714066652725641088318251835023574370343017933090946226155012076677872283,
  800249477719517741202068245788764228831320694628398095165742746216001513591638659025188077991787196573013287131371577865245277826685020549271088465440958254063838820404965996325894581607769828831400433425592053357168351474809483757485567852100619147167322413739150627257524910499156193974893179762249706854573827953377427660679776957987990888072923722915627297508539046291206702404660358020046554056244593099663268,
  632791324121069090208531706866975267967085668068911086577136122851866941276053547099165000343976380735518526733380799089152658524366749641639854016513749630167807164879036521258816764770749481849563282622025620337807937283253786773242521015948674361177550745002124970299903891492792043292538454975381439325524694353829627117728700321049298161972626158087130341437804824851552287131010383056469621763113794363709879,
  698415951120971319657382477516807236517547821238102842500056330818889365063763526870637212233867384859473264168685843985629623931746395273896447773208778290643729913813726366729712175085038896148500758722284048209329016013762692773043920416142993383938472789091500898237235420305061407817841218614412977226915771797805529684136280584918095891217390975681714521927773263264281394486482875811016965007854435389904315,
  711266175555872667192786183988709736379401604810057623636130772496432994400624990859999193976382043559290696686650830881421468527753338546230293758861714409890488951301847531137821829032751308095930277097618346594615551660534918013191271447698412038739952857326438498118635343752405396323174272866409251629936557275651197238732558049494682534019828562490834638034096598402580461119556695517461381998910443995120389,
  1111282622418519966739197379764837535470230107495673770165305823081475669087307583897966314130002233839120373582657197729819364905050739444457745984004621528052406540109925334571678569710967122435145197327416323200463734649914151755114581689066420572094065448549456952347134003927229089933848303005947551843382019986414324825751527232526451412044988798933691305404469466322728756876598849715488844588111447360876907,
  621551077851251011883200470308520772700142745623652917910192707441850157601253853924644930766402712874729549043903020610443186344221059733384805630001274170517131189355551618758509664653547266477014476217756824622009981557879657173430584688563232941340522730528289576048325251419659532847747037351484175350466839125021339492909069629740411101571990174012897754016099071289596905239593313861305423264461687281862136,
  1061007223686697234256625251166476986968596416046649409644902923624707784813226703597127346821960272336636013423352238649603012994720471438655781022847770381434301499539012138993892716964920705488930714447912856650524706768554419051323544952058813091438424257112078140300885920374456810728211594960268690790259794541140946979385965563751175888817621641731348502240731341847269774672633057460836071716303462375585040,
  670486669569749356580228726574568903778396042295178730689675721244029389047635404158551680006143260862242165124842208892953852823443288193989066076506302249035188164698525486191248623977424030310048385566302685928241204546146947330949715354110315356378832240972343492102662233214338165918796793183720247436645288793635063336041958682034628667186329316771861573879962642353421454029520863569339654203477221885613579,
  1077305915308719351977680624381393659913096088901922619786298725430052050393524270661252796756795969106183244673071560351809779239845658973375034187218991449656236514278558606853596207734492282427023221612825506131920686366031745767202263620881326213765090371966906379047889987991091971513810226124865297321873165389657798999891670971213879874216221476134144374030200250953881596009392561544158634364098469057544198,
  593320347579793642564325236630328491407051772839640182355444508515014913301157726264848884836470932195619884727012570270582227367260916906276611703963148902747336936658205881833014960380151244009355644817995806345904652857817742755328899611969212505122098149505018123207080827641502527217602950642030681513091488513782853898421685972675499272453876516337797579643820995447117271497912830081687949492355953457161361,
  606399525019758354436548876035918147326038245493871154889309221870601571898879085185281167286599761960506961624948844907731004751095077890292110085009993185365187412537848391815250113829141798224431242496733556800888300674859213529269170294703895646396319379202897905331510316845907498538395839350884254958103628693767887505140923157163180758054958268285861989136130614544309277848195674406574429496896644362823094,
  1145384513645030457233478184387483116015933631542624767861801223497188203610326635948421109165504562870832357324700798565840086403431002543386087660211064814440010325164797272849454342474517473072349735979077775546474331693657831049648046140125642848468162449437997625623976258416993782966743957573804898261693440475285238609821065950927933178241726363838467058058517788862385315739739062164447329688561465578856751,
  780348995883504387119822220647695670226839227568360262536687890477916694586383458574227108079666869900469314916758949777153426256415000159422292868854359176622345555919954890796740963645515250510730742558996852830101685571150041313917018770348435984696213568756277803772993630345713486225844862628718680829368709630071355628105610982523874709759586583009468249691379249243312211252734367928937610922257526306886710,
  1018970188781384556716175761133996763043946988172584691855610212516874006680180245033723640775663980176628593978293892037295951592319686657489129746798262605830501081090199675837261749119318129740421231341591133540642493380621895914327505254417902688473928426988507555923084739529012891588832594079011344999059252087431751118760341437759416139638246188555299765551133803650543397132947358650024627010634650440494040,
  1095144411333377168866567513932941382405478478700034489054363689336471091028211949820408764028077262516644578228945842296289967961588936531866531713179278223473049131354026414961307864122008137417987094416430785123690218748602920659984211330539220500359663555854458861964121157864453977341686866065088048801658342419575099241461608560045300677190153563198708848837416035640640821789911813535383956273199258569723983,
  1061809905762156266422488700258225008251679356403969338095433726311468618722093130965327726325159717730590475082385086403126272048574879121512930446308147880567754407507119497698844613227994352076180929481614538896179779891289628181163602292400947245827303201597208593447083296030261690330700850399595832517424111460385602062672327422906793575848398244668657746506894727868539708786279957656103800350101617986350136,
  380528036357137672841022693303196289288077773287175942144180875565418263885648771045187028865105723659159415843243652092110847641267178430899534934368405991023501663814755301901370094149247492737029874693544355236403806834955282283075124473503580092189895330998777382790371688456057435691281657472529547425419889174578907893024368283059516814934418623382439276000184066551453343296721297130983139120970865666940047,
  778789685424104878182433500274874787743149725219081075613241556493400211361844020884810026136708000887775988709573124668763621135766150650797013761858202402501529376667916090570653164027586089875349885233930818768967901152995083296897602536540435197601922519757446954952988524813150675774861495377854261622726623538760210607921894544677513627631758129871746673368291126565506391581002896783466435086942312032484936,
  1083518330683246355752976988704751568132985858102411344899651511026427079201300927626421649717748646390449079174545584362798753272347364874948691245239897114791817341654941769945343424133926034630698454156005654145097355370584700078780476336274278222321466088621029108786888530309582081544565305665120653331856131080859663578686811189980896759900075875216661351614088049483012460002270886527126637798058039979274764,
  1065797463514375547498043656377282432845406740159345815929047311368964783157599850264312372682117764992598449685685863660154585182740291710803415159909179044959819410701999954575528016066564820493092058968605884849118878250538541819690669409589468421619582410313119983160635627773929545371235548564993824359328891080782507402459085688592357858429784306353860513872830055295158029939914268433663610813465090089792553,
  1025923670984295482204730974601565105290843091000499811152425921856799534371277979708217928366299809928833567329107637394532319000903611546820591664484162844378594914566444631520391811055712065886527935535961482626983135934034092683240937005570938749427809080894313218115059361955058944822683459256108879661598630459091728124965263425690]

private def model : ClippedChartReplay 128 525 39 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 525 39 4 :=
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
  (.leaf (decodeClippedLeaf 16 3400641154231040458566626865452216608687468284829960171150796105208360813296711675336690304929016991221910376591647619505514699637996271260202607361775118570714479532907441695898248804969949231112119827945582936396263377903981451461489406836822272 (-771011620861334770456569/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400641154231040458566626865452216608687468284829960171150796105208360813296711675336690304929016991221910376591647619505514699637996271260202607361775118570603451922961781895841642795810711617475554895102768926337778541086339899892975001829724416 (-1542023252169993093023457/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388067258577414188247001361831540614487123580855158326595320872234484231400475220013919550967190825509035621256456281381947832896091233483119885593426833029110677894557932963147068092355327317539928600389433613001383783704019574522342622502670592 (-153632158507137569236203/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388067258577414188247001361831540614487123580855158326595320872234484231400475220013919550967190825509035621256456281381947832896091233483119885593426833029864379630717807543376390094777129184639707029762708528191275117234338845556760847751663872 (-1536321586735209241078041/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351574570026694028736533031599100087438608137656770924388305858459217803197833764572919944076054066703309187549177342796505794746059931949075387307466403762998837757153098839794362974191018157230566973178650465217809427506681473185771332850766080 (-1519774013164687090360029/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3384760913202097590919021139222804256643221252075062377487561040266021262969743734571540185260755720266491732662364553313155310078440223434550522108537997762076869677464324906624041358776884261062688077522590469893412704387411176883183729469517952 (-383705583507106398321567/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384760913202097590919021139222804256643221252075062377487561040266021262969743734571540185260755720266491732662364553313155310078440223434550522108537997762819801864369728867815840836148697020840868900335851748492025454244442244469422530927489152 (-383705585709378161013327/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400020560044017939049944594594391820581236088729792525450011186469163945316924629633514963838754717168517098473382328933170537837745167038201423907425698738347521842298733122781692363014839900242477956974297469036519460174474895434857834355446018 (-1541741813165140424739033/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3396758103748074234359085792885419402634840515610862438215490242064409749959192079854340549830322735066414368400330411682579259935078106813264181034741592383908197707549787363070574482827063996255301643823910230885059834374389983713379625946431616 (-1540262491547496736033377/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391247067960093411682980878789646129186345382770758529311426752230173012324317685218626310383984999715580900129314342388186946730829893781461757746608922589331561516446487960879632465005657131857739535284357785677244502933814349434270990566404226 (-768881742812064825021759/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357837007691080599179958256938258214224778116297540912913986201371567741704334765809765461004541291766771263891695359850869817399853250670711912839306233435168771018785253365649656334257214231112980190711832386062392802422006780847633664401023238 (-3806534158107991971008571/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3399814007878187178394673395068020981857273842514669797009278804470519671443209855629668211494147109689585092398672734927682028915561995692152855102071717793238982803572590770539183441591382499072023717745337105856353786011254759928344868603646216 (-192706023697691335617231/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3326843164964456867801415385139597290650702629947296899427263163411207452357208416509865428453374045759550114509747328898933981686675434714793545038835648625844594802568183481779929777086295228597337695700527193774063242984443982662575943765332098 (-75427975922398546365291/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398881657969496082096876712542431062969715986096162462399703764407703623056428409921125366317517064396935838576391310667559077731061477358623520119362668404180288158057078151089681265300575321263454042885703064402325986789738538183752472114843914 (-770612718141543121614567/196850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3396348593892942786770132511734644710456853936839535207939928854476295749977001672469274154148532742853623562723952449593937603965670092264607271847053121543673122127665358320804833910279129988295646124306098863400683156354633017034989748198396170 (-385019195824405544263497/98425000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3338838558272168335606107064285622968630089668166810566133305714067119269398968084712738613508648487672109546630904464424984238002728399905904826721608456885309316109354914831931032473206384103556930598315964811142383639339736034283812427260502145 (-1513998807789898259718777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367145191182341201447278204206408879691159482580152625524257585399155611421121035920535252931871357075676269556162806498956115971118278442386005329347559719133053849063905587501477907486302085865127263568366345572962004024296116442292194474504321 (-7709095343135149278452307/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840345040316993695557562572943338196715577005258915883956642761681221801096615949586767880097516037935630686396310986619845950111560888025464179919731459696472082510788528626095704939399564516944039495116025470247285674351885393745434606602612866 (-7680904862898937512287361/1968500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3306627464301436051367907497177752570668546761954782740126080412956007162632287430713603619613903253368848550555394425926357730676187127004287393456450125735533766229054069804083756693037060064676444347492930952239366720610652848726852076577575178 (-1499392681912963884822057/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226495356215311879637314985512836535136307642669107053449902824183653766344489985207938917298360342347904216004720437881191435446483341850691765334481118512318391352557269942962617716725189861447014189189654782715338555058539976645259304139071754 (-7698751503405159205960737/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3394342771801352149037806912584959934398697460506938005076952675714850062259307978663344803944605494159539717749199375309844330016971422792050245924166489401744673927482207285880331355777057175839217977353318684359813250716801985342336070256099457 (-769583627872873254740931/196850000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3397074808386705024004925093864614609595285463245533196714529992781106308871187527335844689769419198840361814492306910955333973985928483688605377721882192755167653066958285264420242597099028684957254597540959196401055266811573398886069382073110795 (-192550761654959224831653/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349479485101269383290459606071941922922476805029422176741264853174733501186206556678087725867589400684797615986384611817309568827271502475160226120963210723865562920659777639188048988566746653160211566849508444374302192827828747172139745933873423 (-759411957662592774890877/196850000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400505137155382328080080477003607945950066400370003751468525821439207151567759656817386187671594205600467879910722938655779771972168823486125535925041928016273272674255659493862796891856638728145061753370882993168778634892546767358149199143719184 (-1541961566899566166154319/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3360052924331169307925411513489289871373246975023643273963561051758631171311095797908485848750899927945363599926613750530108441282730968116010030998545987469245966341225496920677255094761286966379533357921386683114742140703963145087718359845916945 (-1523618479686016731079497/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1650522334968043402825834552275897427352733747690045070206921344796834748389717633222251531887037142392538740092562304448261296960833853071245212373932378223237616185108979647385900525047388913514765973178088455220475139000025947945690482945331475 (-240084701958121582523583/61515625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662886697756280648823306281961153146645076597018037282390851366348454173951996295709697085237924694194020425913579734283201289614121725914773257092704476611517826702349410607839147253279999107372989695236447190922848945737594742657600200738767123 (-7616081148436555626186003/1968500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350930403366774093612469491659784498884625988090430566023709519609436140727985543925964852462933354770134961146213770786207488787744223767517831367493775974685397691258594118297093376583888133841505031355100774086818700466970931501137610665222420 (-949676182091447450457093/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2268882294357833840888750764210983842156676253410350073655284805784858413356636822085347439563695568443345855478929311663453386033466354996883245983163960930844989464567045733323957238550026251464493282136704366010450562007379531029898586494972181 (-7705708674743850323190513/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2594646264097120096118961594248469983802927717617043525236891645372139763138272197676073200696047892709112964319715690663574679863390608047959829694372243645800656327011453689417735269603314398325862036932762315115527179232480138575302125539688719 (-12053820780004746881877/3100000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3398964409070485252916730100967275712028528313930430473463317900661318187678920405474248946037682624213602049147394522942953521274842356721174431397492470712019173296226693230198034353570126464803992430553132662593215534437543011728839921353761035 (-12041116572206805439773/3075781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2821307494454082095204916799671501843452326288800081345522100716853345494692926069409134958578500209779060876385977020121799641023581092794903107002254215020971922804092119727702292007564556295283071009991545621524558851677709653310272179576484111 (-7644308138033794335020583/1968500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3366624070226252762888386179553862173052330051976974693506257787724257702595532824374534825167536058227784795579233927760289955350795402129438480842961210185646366698400841239933402747287262871893726963417173018256014088730545937004766640326774915 (-4770619288611535498089/1230312500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355519143361575938734860821000436536275054677085020897735728124717214313609939009771163214481791358243389539055052532641810910263287911452219626432278180011276343485918761732425246614581912222605659764442790399659110828937169726605094487973253399 (-1521562659902662143800787/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388321945472432440583363795626886821247091128290853335020292566441039135805097686064066485692421484473107482454171437872240263251878625037232951543782008202245478590338553621933019223604675174356580093774637048702295576157753248691112043366699287 (-768218548357612041600213/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2984925070712783392935674908111497117195215965832858057395983277015127546316930936846052620952575489640315822060087223754418584261094426208128036486301184400205995066779427200813358809543508436559433730297051521882733231256396523694316379449487627 (-1533230678584746766175967/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2694232434525827095526449728217535921538897392113491917739480787842594083856879002973352629529307170575528977216924356333689694255103497552143870303512915790380177479093557298570772202943115883370573591878958193239623190552484746553397122217627928 (-7702419261312511095627111/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2033535558451143285535543192107700014101911508235424982839926177167019131948447337167289356195409108556646589987675849973236690869599307443233350438479791180250330423994635276477305021792927276539423309792030850575482338552301976010621733464264986 (-770492197210631456566527/196850000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2621828737495931226860314858120859352599967088858230195565747268955700649406153863011346494877086857311743580472150306318710315711967412168802893207455556567811528207115396932568821704834603213399098710057815338617146784408412997587002590949282075 (-3854790373967408423057241/984250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1940342034296783171580853738921345475813713245870884185357704338423590436285362664371973110753872216113751965750685146809113960289267793795502743409843271516239130297312902972062435414550263577957912836035543497226412411751597638028472934291656986 (-7646514521908883892263691/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182070644397610625154190572534987839289252916848720671414887676963174975359621557483581595008105458430792001328314778934036484689470703740273950122681117118199662870393817354934687446718689400248400894206139102406310032767784686320932126063431965 (-7625173241653627668850191/1968500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233305170142615970681121133445599173881621879786817560202429218985463925867557115366412856439762899968598462851904169539032713021331390212291221630846875060542485131258053088110277948931996930862598407597193985369441795232240609027056829401817375 (-7652302025459396437834593/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2168597909886596210153526083785513596705719095332504080969424741785544429543610728800099850641687180922373470457430615274482350351207335343979219476836736341879495608003966847014207526964108133799629548777779084764235876767260580134478449103241500 (-3844660528419470640125037/984250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2806996659181484199157971146880235148674432925743766776871011167513673744361094429183968402055772650684432439965419577630903573734564299426758666615757959623233941001461256667817012315481517103876288661832221342744857388061822840219553267632918815 (-3837240043542658014604317/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2622964826501864176271164628287129590053953825968199216515582510402511882473018950776902741581508279563205646961276085870460412714810789290892430554477799574526566312728961673759121995671690529401313308691947822558846107718840166712881500316963103 (-481180956401488615516341/123031250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1984475538073504331341813961435134413620814526394568750821404904111409466619193961591310637177235442412256455967945438747768344227604390151464190444285340939309503660874561380556334815207344505844129881871316341573581998911210773359685505453207838 (-62086909294422809496711/15875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270890602257286541826437982958536359452082204808745573801553104134095378510328532413090530156446161468063257402675597043099714727192404280496793046831273891289367076211634039767674830419555279807637734674217220409180736081469279298144566924292382 (-1533534072225748084964913/393700000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2429499654825710222390635469679369840197206088411953063477632804037184546105423595557239489563233516356664172355888336118192515843733904183444723517105065988810702264783691044143224600769412702127680349260395652195407862205110420611876654882263171 (-383152270336079575816539/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2351263476827691752586019933259224064666026008360204658186271303326005993715863021782062911407621464357652600020540725936444727661895962498131723857083769309806306974320834200837217003345346131413721231109321663943397863681063191993976325480730903 (-248490650685889397817771/63500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3394749312306306462918623451756942715787425207328142205018845517661225578225026857637549861104750586054217218182001811797137509901759036866491937485808714362723048811597772763912047100187962593781228136805931697151050437793680555670713722565427490 (-7696758001891851041213241/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2517594934960574969132048120474117199667572203165710597377230064170993450841276107121762060744889656376197996801058784427351430706321869269575465360447036111520038303827092954903224482551878336501135740941120017214851541033880368918996593145864483 (-381278309258156395778241/98425000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3323096652495776728907915483654329110568487414888666849679286029177474279527480570669238118477420062115000671061315579995575238619463079990319447160558245097350016051885191941099304418513558099851726147715269542372209232582881525485075357329260820 (-7660023534368697653620917/1968500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3371468929697299316588103278363991157173694828763645590896527647715906388600060504208227407365392918469304884434597459594927403171535833243292695281464343031209080615231164317199818544365720511148004222193870220154863515802892266570153827600060693 (-3821987839547365958466327/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2178813620560944381393823825255570280778062710115854768801849582324049252588374672484074471988433978799790341966831595020499262293110248168622905154915878281049759619060036795337045678193528480068335834810925129460091052360129893336468917953675541 (-7672529472325006777277079/1968500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2284867270097849473175437751715153214728770374708713573022049129895425265961399788891453634245063590596002034571515149298324387958322473268767825642732202809720374399652767635798252250025420744060201462496803597922929952278099475338434210549584164 (-7708463936623620030343041/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1384845874944085437657943787654815661597045078329003186708164779899121274535694838914705679144606643292531648298837186996919088234302768988410509991769354642818418606861077956572701619280977802245347073611136041589916642500288074935586853655654693 (-1925438256664220874208419/492125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2226524409893180569912897768579146921658716758438544153384423501693627924814885232354746959207540218874204400820537635623117665280675931704702225907977921248442768944560150326095500961471766183874394432890431549119209388993400000273106044202307876 (-384793889169626075990709/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566109491850668071405895031436795246887715110714654656231618100212576162466630502633829369022406825211631123730683089163560736266322263927146527577046451164207573783579951548154914205314884601450021116223640254810227129030116917001684971229499685 (-764658879111021745131939/196850000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2706800000775129116709618925284240163526440407900721293248735511914788670807781232706984135443055714472569336104376597018015616794813333619609185082859004661842839028301363457677688012735398979840547761847350225372993781362049090314214402267443492 (-3826203622578630550665363/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743932986342374677035219523443183818541523924670072722556576532936350190894327087766206978415298712786929922065886971776882547002525325844759542030885725575009914144003059399753657401370810486134386651503364712877669881292154151137577340698403108 (-7645857632842745873201037/1968500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1687394397074290258231675665482928763145500382138772297070734175930044621529485264874154444224528577281758026377691581846039237469312840506460934308662282809171500404961097089874731320596838371492853771806442416239286233470114034848666376161059109 (-481549562480298497738151/123031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1091539429193302961050064690533587283540115015720642071765889761999978966361033369019260547852888463066875379729846925277308947130626078015768621366221063776835327243051857999962417986478902750376089558707508933122381658265655240150057493441311013 (-7654242873605058970804989/1968500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 964594838344322860461240720388581093950222409224343486544298917489868223805940118616190140390410098376016865541304026357942102984937713598408562632056677791981358594545910439658417674543111789733559613335603901256660415323641603310079341085671715 (-3850158086043383694808971/984250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2818682432615900172270527818675107897993451297808912361232979257750279794057816003893295360566191590850049492158978725083549033572725859984914518437195828019508871644446872240784858601446651951568573404257124408034105662906890474116037501071741204 (-1521872840579611931082051/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2741936633984424542765652921838191933593003238356416992867278982866985117503865024828090742714593949387778633601341888758729715537931110336905247531120091657443016105156642405092763031984737486125664788694868291513585852771120872773335360773570689 (-15261562885248690043137/3937000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1662398407283110668526001408947971688311403933076357991919913268083497859386969141220028308062862918088614310585030134237225084144580957108334594807255271223080976761639512199569621698102056453545919633950617794722787352057458532915293912638664981 (-7655394451752977387896539/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1831971744636148611976659692979339738455222070191342665213011149432863190675739353901041527803845451250941611300533471010910928855097060683966595186660370716910840612059105828600313920211421107055019177812485451810971925859282334279744139479830805 (-299613263985990149495829/78740000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2239688034120146005335659738291946340265625715821344125600686244449968320914760920429900598894959613281337116142132601873847982508093438218349085496273779932855203813255336269332370478467444132107010814910357271645686192723783103472007557480423553 (-378742772168774674641243/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1672174471802722155060304155686053718909045379060048046018354822086859335856752984096691949431484670583723910531885182609378257974279437141333780506357063186933437628088335257327144558566363208399312469197816928257150629556534013470171532280828181 (-7709697668292998764234563/1968500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3359919902652620243894210737179834285822944037061006956168977419355675944365076829094833777326299113698915901729224101798995916521635105366831075930786590658285085834918900163867253104552068856394364494058620666246125657622712901164743692893643020 (-1921498783376068866382089/492125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2478164621395131990444375967851335768350605383457041989508304010734875913846203633497666818533711669015883667916187872849876288298125519033866541693254120295787364983321091038976996498102603911759829082809702054316441051198969679400220890315333912 (-38443168752827733577983/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1901333785207396399410282834024456137394066720955186333270628000591300199473439359003622749975096204208944815305523629986717325089967807743939921710344952357121025584193127187822269242435188052925780400974465822172382854207797623979355149007863938 (-1541503580418953961351249/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2161432815815290147596435981805998880009821332426085779505131931570663224542237172677166487419291674287468032100094590415153913440446657307434640471933157884501568811733178347948626858088316812921007090742633588333983829963633811411817852035641625 (-3840460218886030714793571/984250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2639133641483548617904241326184928185148720148129015854357860361475032454245559011936801646308613426378349907338187219821841874607562076016608911936877203333410769771369217175878980044066308044372986220014214997040168919852089724377850959298580764 (-7670676215665540264999377/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2009504216763563980792691479604098505662788504130785154398072448417248089196769667777730004936100447293175900362457842253297919034780265382286273987168684868602288763953349114776151155568330300395019283579801379303945321459942641142200191734391070 (-3811784526135993429097839/984250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2535019029706180407314179147288062387256701674571752281140264772436755365589352985607934914272711700351578879075340631027145352841013716790778832501625043025047458636081261283543671977710471731367348901291122295355428449826338517402970867201233183 (-769155919909233771438057/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923129779244078266493086224997149983473321132517582967353445916290965903569966393572172639773244052190426928076568528594547369047390317516075564604992951800190077529877011063468237035501365014612845495730674087611617698457512264102328538405294366 (-1535333428293374079750417/393700000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2806341292341071278044260909856452639110114090337212541794909401196979382788837766202977349745895687238748562343582548539778263111770844173143557859988732760969518159402313429478795228139319418477530469721411826407864942560620227640895833550848268 (-763783312598263562480589/196850000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2469177622614698529256237084748847686744945004924103207654641825836240202578491894767629635035658964904929942271050547649349112688482646343901675536839996061299892035875428035768897229238679643293779135745442295289887147360680107305847647924846723 (-7710331239309434200712373/1968500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2719103190670939628485489489440840474371926015068314357452170216158969206500678926868361791426348124642100836766059438226984441445488376056096009403757621443456922200726071398162181335915309081279779423587834925835130094350537249495408674935681153 (-7602940242208381588213833/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2032614721286121406842081726448866588647078081441662387753343812694437755551867134550743949819321681766990159703983023241671364682558117392444942833469909812759771089869203173236208600652035653890844304156449218529278431503668858550307740113346846 (-7670153514910451224398417/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1248905715874248903009171862043172296374264773448001444942079484032919347410287773539049140920758957676558293936438888644374512665321176491658569432136001140151124142373014200425413526253449389452367664742391740543916543299298383605138535122669856 (-1490215977989058674766291/393700000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3010717992416417855931004569290584147356179016187931313597861817336233210604461625782253547797893962126382474055261546455555238452367733063869543618097137110564024097553297511192102327167649174278653505627917085866102168101025941164377024891166991 (-478981887638321142839781/123031250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3241908627858502614320647556004148855553040023262942890810854567013727478937553720681880580698785649869987212680249059650807821481920604504304028513733807686075205042210182427036860728738834822099302181438259549756796153229130018872147607850598690 (-959933159897021657545959/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2513929141932236456850147289843229981876309473666966920225225654576730966881157218136966515688643454326734451717604117063962175316681510566985109775427167652745281446752663653456327809247752565554993401452943101162728431943413820939257358647169315 (-7614478994850519760055169/1968500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2205713693129750517743866813946565489791409686321690966522829308289038560420146165840770673639815876492931359721063052224836495995163355498613333132194105520527384075497377966210362009991139521180957735049899469106806104590792002577481735549866114 (-7519905017845296346257/1922363281250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355490149778782700443619543941303357785398338708008158234527481714332800135425209888275943117421571363166048656408283176710305703884321077334018832853617215822487408199562464667940105821031870742017929407732309734319540272687972415963987679043714 (-1504775240054205346060749/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2311659534417679814617786963998106991399799854612789608900643873633913534583136756749056478788973480886687283601419049627968613236168277683520053303916403142909855428080649989031164176957364991565449645187013307242419953719561183228098864880800036 (-3845263181358444471607857/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1719924227344300927382551090674923503207007288145118525793266522635739011862134067742744879595331894156671336718615260101711597223365351732927828419693496683375177739766395998162054636144052502971844355501038374316114659866277485552499348262781221 (-479525827172120434942161/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318721389802383196430584334027754830003496259215334740908688699397393458120893128516897292887469953284609101099652276191843794110371103916791607042045963077315895223762885702660693276421389350154314808944439776982236972249951799070147697932710179 (-1911340205169930092749131/492125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438347667180307956610537217698292093884658894786652126022208520948398926931327975105612394246153788176948858331275878088988278413456198144680293310700724946749174132610099450633662431359744436731751871065501702716025037640347537446072823369785473 (-377371848932565735210219/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2489256186184012414569581609996923525819978036129296292085025753767639168589546407903141154071965687699522939786438540963356447882961024668952641262064528822650461680487386569912272499948268333298631850194056692607870036117800469689960848342515989 (-383291278548970694878209/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1400752996406210644945847576979698273466111254021632831139469282256357609502566232539950287447756823596854275018276778359317338427435335594443427449074820125409161030278061124108804298914770930881138495788219880157025200435802607303702362446188815 (-1472358207362463841831197/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2620380554158221209155945262384649197210548419311883473326394923288199488332566186880285739795746859823007711336852321548311339801004333830841057076345148589886027267441076823845283498675510206422907176102730024395187093044511476834837632709550372 (-59994314020605915659553/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992122891079282018414970136036236401657293176263322508574475143623583330608645610165617709097458467029515985510182470174039510604435638845480373053477299628614059277920976987664849995409209852600247542564448647843468674144306381781742555787252005 (-1918388756591790203315379/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470754306814279369712228245544482009058690651722455913589631825584618093852697803356678113523916111589957577411745975370461005899952824875156556995484238687533069083930629480884893066906088133903502108832923850505641444772223710814786139997319459 (-7641361491709502020637013/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1410052480222391322692895785353016636183301490963472212572526367605701826053360751658447376183383063321849319977532345759757778635875410569280487263864073691330548031094722036109702301975677076708212417712247199779432437766861677571376802733576463 (-185778054015289640667627/49212500000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤525) (j : Fin n) :
    Fin 525 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough525 : ∀ j : Fin 13,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h525 : j.val<525
  · let offset : Fin 13 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough525 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 525 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400641154231040458566626865452216608687468284829960171150796105208360813296711675336690304929016991221910376591647619505514699637996271260202607361775118570714479532907441695898248804969949231112119827945582936396263377903981451461489406836822272 (-771011620861334770456569/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400641154231040458566626865452216608687468284829960171150796105208360813296711675336690304929016991221910376591647619505514699637996271260202607361775118570603451922961781895841642795810711617475554895102768926337778541086339899892975001829724416 (-1542023252169993093023457/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3388067258577414188247001361831540614487123580855158326595320872234484231400475220013919550967190825509035621256456281381947832896091233483119885593426833029110677894557932963147068092355327317539928600389433613001383783704019574522342622502670592 (-153632158507137569236203/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388067258577414188247001361831540614487123580855158326595320872234484231400475220013919550967190825509035621256456281381947832896091233483119885593426833029864379630717807543376390094777129184639707029762708528191275117234338845556760847751663872 (-1536321586735209241078041/393700000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3351574570026694028736533031599100087438608137656770924388305858459217803197833764572919944076054066703309187549177342796505794746059931949075387307466403762998837757153098839794362974191018157230566973178650465217809427506681473185771332850766080 (-1519774013164687090360029/393700000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 525 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3384760913202097590919021139222804256643221252075062377487561040266021262969743734571540185260755720266491732662364553313155310078440223434550522108537997762076869677464324906624041358776884261062688077522590469893412704387411176883183729469517952 (-383705583507106398321567/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384760913202097590919021139222804256643221252075062377487561040266021262969743734571540185260755720266491732662364553313155310078440223434550522108537997762819801864369728867815840836148697020840868900335851748492025454244442244469422530927489152 (-383705585709378161013327/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400020560044017939049944594594391820581236088729792525450011186469163945316924629633514963838754717168517098473382328933170537837745167038201423907425698738347521842298733122781692363014839900242477956974297469036519460174474895434857834355446018 (-1541741813165140424739033/393700000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 525 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3396758103748074234359085792885419402634840515610862438215490242064409749959192079854340549830322735066414368400330411682579259935078106813264181034741592383908197707549787363070574482827063996255301643823910230885059834374389983713379625946431616 (-1540262491547496736033377/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391247067960093411682980878789646129186345382770758529311426752230173012324317685218626310383984999715580900129314342388186946730829893781461757746608922589331561516446487960879632465005657131857739535284357785677244502933814349434270990566404226 (-768881742812064825021759/196850000000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3357837007691080599179958256938258214224778116297540912913986201371567741704334765809765461004541291766771263891695359850869817399853250670711912839306233435168771018785253365649656334257214231112980190711832386062392802422006780847633664401023238 (-3806534158107991971008571/984250000000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 525 39 4 :=
  .split 0 false packedTree2 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3399814007878187178394673395068020981857273842514669797009278804470519671443209855629668211494147109689585092398672734927682028915561995692152855102071717793238982803572590770539183441591382499072023717745337105856353786011254759928344868603646216 (-192706023697691335617231/49212500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3326843164964456867801415385139597290650702629947296899427263163411207452357208416509865428453374045759550114509747328898933981686675434714793545038835648625844594802568183481779929777086295228597337695700527193774063242984443982662575943765332098 (-75427975922398546365291/19685000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3398881657969496082096876712542431062969715986096162462399703764407703623056428409921125366317517064396935838576391310667559077731061477358623520119362668404180288158057078151089681265300575321263454042885703064402325986789738538183752472114843914 (-770612718141543121614567/196850000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 525 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3396348593892942786770132511734644710456853936839535207939928854476295749977001672469274154148532742853623562723952449593937603965670092264607271847053121543673122127665358320804833910279129988295646124306098863400683156354633017034989748198396170 (-385019195824405544263497/98425000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3338838558272168335606107064285622968630089668166810566133305714067119269398968084712738613508648487672109546630904464424984238002728399905904826721608456885309316109354914831931032473206384103556930598315964811142383639339736034283812427260502145 (-1513998807789898259718777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3367145191182341201447278204206408879691159482580152625524257585399155611421121035920535252931871357075676269556162806498956115971118278442386005329347559719133053849063905587501477907486302085865127263568366345572962004024296116442292194474504321 (-7709095343135149278452307/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2840345040316993695557562572943338196715577005258915883956642761681221801096615949586767880097516037935630686396310986619845950111560888025464179919731459696472082510788528626095704939399564516944039495116025470247285674351885393745434606602612866 (-7680904862898937512287361/1968500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 525 39 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 525 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3306627464301436051367907497177752570668546761954782740126080412956007162632287430713603619613903253368848550555394425926357730676187127004287393456450125735533766229054069804083756693037060064676444347492930952239366720610652848726852076577575178 (-1499392681912963884822057/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3226495356215311879637314985512836535136307642669107053449902824183653766344489985207938917298360342347904216004720437881191435446483341850691765334481118512318391352557269942962617716725189861447014189189654782715338555058539976645259304139071754 (-7698751503405159205960737/1968500000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3394342771801352149037806912584959934398697460506938005076952675714850062259307978663344803944605494159539717749199375309844330016971422792050245924166489401744673927482207285880331355777057175839217977353318684359813250716801985342336070256099457 (-769583627872873254740931/196850000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3397074808386705024004925093864614609595285463245533196714529992781106308871187527335844689769419198840361814492306910955333973985928483688605377721882192755167653066958285264420242597099028684957254597540959196401055266811573398886069382073110795 (-192550761654959224831653/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3349479485101269383290459606071941922922476805029422176741264853174733501186206556678087725867589400684797615986384611817309568827271502475160226120963210723865562920659777639188048988566746653160211566849508444374302192827828747172139745933873423 (-759411957662592774890877/196850000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400505137155382328080080477003607945950066400370003751468525821439207151567759656817386187671594205600467879910722938655779771972168823486125535925041928016273272674255659493862796891856638728145061753370882993168778634892546767358149199143719184 (-1541961566899566166154319/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3360052924331169307925411513489289871373246975023643273963561051758631171311095797908485848750899927945363599926613750530108441282730968116010030998545987469245966341225496920677255094761286966379533357921386683114742140703963145087718359845916945 (-1523618479686016731079497/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1650522334968043402825834552275897427352733747690045070206921344796834748389717633222251531887037142392538740092562304448261296960833853071245212373932378223237616185108979647385900525047388913514765973178088455220475139000025947945690482945331475 (-240084701958121582523583/61515625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2662886697756280648823306281961153146645076597018037282390851366348454173951996295709697085237924694194020425913579734283201289614121725914773257092704476611517826702349410607839147253279999107372989695236447190922848945737594742657600200738767123 (-7616081148436555626186003/1968500000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3350930403366774093612469491659784498884625988090430566023709519609436140727985543925964852462933354770134961146213770786207488787744223767517831367493775974685397691258594118297093376583888133841505031355100774086818700466970931501137610665222420 (-949676182091447450457093/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2268882294357833840888750764210983842156676253410350073655284805784858413356636822085347439563695568443345855478929311663453386033466354996883245983163960930844989464567045733323957238550026251464493282136704366010450562007379531029898586494972181 (-7705708674743850323190513/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2594646264097120096118961594248469983802927717617043525236891645372139763138272197676073200696047892709112964319715690663574679863390608047959829694372243645800656327011453689417735269603314398325862036932762315115527179232480138575302125539688719 (-12053820780004746881877/3100000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree21 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3398964409070485252916730100967275712028528313930430473463317900661318187678920405474248946037682624213602049147394522942953521274842356721174431397492470712019173296226693230198034353570126464803992430553132662593215534437543011728839921353761035 (-12041116572206805439773/3075781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2821307494454082095204916799671501843452326288800081345522100716853345494692926069409134958578500209779060876385977020121799641023581092794903107002254215020971922804092119727702292007564556295283071009991545621524558851677709653310272179576484111 (-7644308138033794335020583/1968500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3366624070226252762888386179553862173052330051976974693506257787724257702595532824374534825167536058227784795579233927760289955350795402129438480842961210185646366698400841239933402747287262871893726963417173018256014088730545937004766640326774915 (-4770619288611535498089/1230312500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355519143361575938734860821000436536275054677085020897735728124717214313609939009771163214481791358243389539055052532641810910263287911452219626432278180011276343485918761732425246614581912222605659764442790399659110828937169726605094487973253399 (-1521562659902662143800787/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3388321945472432440583363795626886821247091128290853335020292566441039135805097686064066485692421484473107482454171437872240263251878625037232951543782008202245478590338553621933019223604675174356580093774637048702295576157753248691112043366699287 (-768218548357612041600213/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2984925070712783392935674908111497117195215965832858057395983277015127546316930936846052620952575489640315822060087223754418584261094426208128036486301184400205995066779427200813358809543508436559433730297051521882733231256396523694316379449487627 (-1533230678584746766175967/393700000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2694232434525827095526449728217535921538897392113491917739480787842594083856879002973352629529307170575528977216924356333689694255103497552143870303512915790380177479093557298570772202943115883370573591878958193239623190552484746553397122217627928 (-7702419261312511095627111/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2033535558451143285535543192107700014101911508235424982839926177167019131948447337167289356195409108556646589987675849973236690869599307443233350438479791180250330423994635276477305021792927276539423309792030850575482338552301976010621733464264986 (-770492197210631456566527/196850000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2621828737495931226860314858120859352599967088858230195565747268955700649406153863011346494877086857311743580472150306318710315711967412168802893207455556567811528207115396932568821704834603213399098710057815338617146784408412997587002590949282075 (-3854790373967408423057241/984250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1940342034296783171580853738921345475813713245870884185357704338423590436285362664371973110753872216113751965750685146809113960289267793795502743409843271516239130297312902972062435414550263577957912836035543497226412411751597638028472934291656986 (-7646514521908883892263691/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182070644397610625154190572534987839289252916848720671414887676963174975359621557483581595008105458430792001328314778934036484689470703740273950122681117118199662870393817354934687446718689400248400894206139102406310032767784686320932126063431965 (-7625173241653627668850191/1968500000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233305170142615970681121133445599173881621879786817560202429218985463925867557115366412856439762899968598462851904169539032713021331390212291221630846875060542485131258053088110277948931996930862598407597193985369441795232240609027056829401817375 (-7652302025459396437834593/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2168597909886596210153526083785513596705719095332504080969424741785544429543610728800099850641687180922373470457430615274482350351207335343979219476836736341879495608003966847014207526964108133799629548777779084764235876767260580134478449103241500 (-3844660528419470640125037/984250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2806996659181484199157971146880235148674432925743766776871011167513673744361094429183968402055772650684432439965419577630903573734564299426758666615757959623233941001461256667817012315481517103876288661832221342744857388061822840219553267632918815 (-3837240043542658014604317/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2622964826501864176271164628287129590053953825968199216515582510402511882473018950776902741581508279563205646961276085870460412714810789290892430554477799574526566312728961673759121995671690529401313308691947822558846107718840166712881500316963103 (-481180956401488615516341/123031250000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 525 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1984475538073504331341813961435134413620814526394568750821404904111409466619193961591310637177235442412256455967945438747768344227604390151464190444285340939309503660874561380556334815207344505844129881871316341573581998911210773359685505453207838 (-62086909294422809496711/15875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270890602257286541826437982958536359452082204808745573801553104134095378510328532413090530156446161468063257402675597043099714727192404280496793046831273891289367076211634039767674830419555279807637734674217220409180736081469279298144566924292382 (-1533534072225748084964913/393700000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 525 39 4 :=
  .split 0 false packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2429499654825710222390635469679369840197206088411953063477632804037184546105423595557239489563233516356664172355888336118192515843733904183444723517105065988810702264783691044143224600769412702127680349260395652195407862205110420611876654882263171 (-383152270336079575816539/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2351263476827691752586019933259224064666026008360204658186271303326005993715863021782062911407621464357652600020540725936444727661895962498131723857083769309806306974320834200837217003345346131413721231109321663943397863681063191993976325480730903 (-248490650685889397817771/63500000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3394749312306306462918623451756942715787425207328142205018845517661225578225026857637549861104750586054217218182001811797137509901759036866491937485808714362723048811597772763912047100187962593781228136805931697151050437793680555670713722565427490 (-7696758001891851041213241/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2517594934960574969132048120474117199667572203165710597377230064170993450841276107121762060744889656376197996801058784427351430706321869269575465360447036111520038303827092954903224482551878336501135740941120017214851541033880368918996593145864483 (-381278309258156395778241/98425000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3323096652495776728907915483654329110568487414888666849679286029177474279527480570669238118477420062115000671061315579995575238619463079990319447160558245097350016051885191941099304418513558099851726147715269542372209232582881525485075357329260820 (-7660023534368697653620917/1968500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3371468929697299316588103278363991157173694828763645590896527647715906388600060504208227407365392918469304884434597459594927403171535833243292695281464343031209080615231164317199818544365720511148004222193870220154863515802892266570153827600060693 (-3821987839547365958466327/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2178813620560944381393823825255570280778062710115854768801849582324049252588374672484074471988433978799790341966831595020499262293110248168622905154915878281049759619060036795337045678193528480068335834810925129460091052360129893336468917953675541 (-7672529472325006777277079/1968500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 525 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2284867270097849473175437751715153214728770374708713573022049129895425265961399788891453634245063590596002034571515149298324387958322473268767825642732202809720374399652767635798252250025420744060201462496803597922929952278099475338434210549584164 (-7708463936623620030343041/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1384845874944085437657943787654815661597045078329003186708164779899121274535694838914705679144606643292531648298837186996919088234302768988410509991769354642818418606861077956572701619280977802245347073611136041589916642500288074935586853655654693 (-1925438256664220874208419/492125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2226524409893180569912897768579146921658716758438544153384423501693627924814885232354746959207540218874204400820537635623117665280675931704702225907977921248442768944560150326095500961471766183874394432890431549119209388993400000273106044202307876 (-384793889169626075990709/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1566109491850668071405895031436795246887715110714654656231618100212576162466630502633829369022406825211631123730683089163560736266322263927146527577046451164207573783579951548154914205314884601450021116223640254810227129030116917001684971229499685 (-764658879111021745131939/196850000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2706800000775129116709618925284240163526440407900721293248735511914788670807781232706984135443055714472569336104376597018015616794813333619609185082859004661842839028301363457677688012735398979840547761847350225372993781362049090314214402267443492 (-3826203622578630550665363/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743932986342374677035219523443183818541523924670072722556576532936350190894327087766206978415298712786929922065886971776882547002525325844759542030885725575009914144003059399753657401370810486134386651503364712877669881292154151137577340698403108 (-7645857632842745873201037/1968500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1687394397074290258231675665482928763145500382138772297070734175930044621529485264874154444224528577281758026377691581846039237469312840506460934308662282809171500404961097089874731320596838371492853771806442416239286233470114034848666376161059109 (-481549562480298497738151/123031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1091539429193302961050064690533587283540115015720642071765889761999978966361033369019260547852888463066875379729846925277308947130626078015768621366221063776835327243051857999962417986478902750376089558707508933122381658265655240150057493441311013 (-7654242873605058970804989/1968500000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 964594838344322860461240720388581093950222409224343486544298917489868223805940118616190140390410098376016865541304026357942102984937713598408562632056677791981358594545910439658417674543111789733559613335603901256660415323641603310079341085671715 (-3850158086043383694808971/984250000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree41 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2818682432615900172270527818675107897993451297808912361232979257750279794057816003893295360566191590850049492158978725083549033572725859984914518437195828019508871644446872240784858601446651951568573404257124408034105662906890474116037501071741204 (-1521872840579611931082051/393700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2741936633984424542765652921838191933593003238356416992867278982866985117503865024828090742714593949387778633601341888758729715537931110336905247531120091657443016105156642405092763031984737486125664788694868291513585852771120872773335360773570689 (-15261562885248690043137/3937000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1662398407283110668526001408947971688311403933076357991919913268083497859386969141220028308062862918088614310585030134237225084144580957108334594807255271223080976761639512199569621698102056453545919633950617794722787352057458532915293912638664981 (-7655394451752977387896539/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1831971744636148611976659692979339738455222070191342665213011149432863190675739353901041527803845451250941611300533471010910928855097060683966595186660370716910840612059105828600313920211421107055019177812485451810971925859282334279744139479830805 (-299613263985990149495829/78740000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 525 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2239688034120146005335659738291946340265625715821344125600686244449968320914760920429900598894959613281337116142132601873847982508093438218349085496273779932855203813255336269332370478467444132107010814910357271645686192723783103472007557480423553 (-378742772168774674641243/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1672174471802722155060304155686053718909045379060048046018354822086859335856752984096691949431484670583723910531885182609378257974279437141333780506357063186933437628088335257327144558566363208399312469197816928257150629556534013470171532280828181 (-7709697668292998764234563/1968500000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree38 packedTree51

private theorem packedTree52OK : packedTree52.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 3359919902652620243894210737179834285822944037061006956168977419355675944365076829094833777326299113698915901729224101798995916521635105366831075930786590658285085834918900163867253104552068856394364494058620666246125657622712901164743692893643020 (-1921498783376068866382089/492125000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 525 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2478164621395131990444375967851335768350605383457041989508304010734875913846203633497666818533711669015883667916187872849876288298125519033866541693254120295787364983321091038976996498102603911759829082809702054316441051198969679400220890315333912 (-38443168752827733577983/9842500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1901333785207396399410282834024456137394066720955186333270628000591300199473439359003622749975096204208944815305523629986717325089967807743939921710344952357121025584193127187822269242435188052925780400974465822172382854207797623979355149007863938 (-1541503580418953961351249/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2161432815815290147596435981805998880009821332426085779505131931570663224542237172677166487419291674287468032100094590415153913440446657307434640471933157884501568811733178347948626858088316812921007090742633588333983829963633811411817852035641625 (-3840460218886030714793571/984250000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2639133641483548617904241326184928185148720148129015854357860361475032454245559011936801646308613426378349907338187219821841874607562076016608911936877203333410769771369217175878980044066308044372986220014214997040168919852089724377850959298580764 (-7670676215665540264999377/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2009504216763563980792691479604098505662788504130785154398072448417248089196769667777730004936100447293175900362457842253297919034780265382286273987168684868602288763953349114776151155568330300395019283579801379303945321459942641142200191734391070 (-3811784526135993429097839/984250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2535019029706180407314179147288062387256701674571752281140264772436755365589352985607934914272711700351578879075340631027145352841013716790778832501625043025047458636081261283543671977710471731367348901291122295355428449826338517402970867201233183 (-769155919909233771438057/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923129779244078266493086224997149983473321132517582967353445916290965903569966393572172639773244052190426928076568528594547369047390317516075564604992951800190077529877011063468237035501365014612845495730674087611617698457512264102328538405294366 (-1535333428293374079750417/393700000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 525 39 4 :=
  .leaf (decodeClippedLeaf 16 2806341292341071278044260909856452639110114090337212541794909401196979382788837766202977349745895687238748562343582548539778263111770844173143557859988732760969518159402313429478795228139319418477530469721411826407864942560620227640895833550848268 (-763783312598263562480589/196850000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2469177622614698529256237084748847686744945004924103207654641825836240202578491894767629635035658964904929942271050547649349112688482646343901675536839996061299892035875428035768897229238679643293779135745442295289887147360680107305847647924846723 (-7710331239309434200712373/1968500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2719103190670939628485489489440840474371926015068314357452170216158969206500678926868361791426348124642100836766059438226984441445488376056096009403757621443456922200726071398162181335915309081279779423587834925835130094350537249495408674935681153 (-7602940242208381588213833/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2032614721286121406842081726448866588647078081441662387753343812694437755551867134550743949819321681766990159703983023241671364682558117392444942833469909812759771089869203173236208600652035653890844304156449218529278431503668858550307740113346846 (-7670153514910451224398417/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1248905715874248903009171862043172296374264773448001444942079484032919347410287773539049140920758957676558293936438888644374512665321176491658569432136001140151124142373014200425413526253449389452367664742391740543916543299298383605138535122669856 (-1490215977989058674766291/393700000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3010717992416417855931004569290584147356179016187931313597861817336233210604461625782253547797893962126382474055261546455555238452367733063869543618097137110564024097553297511192102327167649174278653505627917085866102168101025941164377024891166991 (-478981887638321142839781/123031250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3241908627858502614320647556004148855553040023262942890810854567013727478937553720681880580698785649869987212680249059650807821481920604504304028513733807686075205042210182427036860728738834822099302181438259549756796153229130018872147607850598690 (-959933159897021657545959/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2513929141932236456850147289843229981876309473666966920225225654576730966881157218136966515688643454326734451717604117063962175316681510566985109775427167652745281446752663653456327809247752565554993401452943101162728431943413820939257358647169315 (-7614478994850519760055169/1968500000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2205713693129750517743866813946565489791409686321690966522829308289038560420146165840770673639815876492931359721063052224836495995163355498613333132194105520527384075497377966210362009991139521180957735049899469106806104590792002577481735549866114 (-7519905017845296346257/1922363281250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355490149778782700443619543941303357785398338708008158234527481714332800135425209888275943117421571363166048656408283176710305703884321077334018832853617215822487408199562464667940105821031870742017929407732309734319540272687972415963987679043714 (-1504775240054205346060749/393700000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 525 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2311659534417679814617786963998106991399799854612789608900643873633913534583136756749056478788973480886687283601419049627968613236168277683520053303916403142909855428080649989031164176957364991565449645187013307242419953719561183228098864880800036 (-3845263181358444471607857/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1719924227344300927382551090674923503207007288145118525793266522635739011862134067742744879595331894156671336718615260101711597223365351732927828419693496683375177739766395998162054636144052502971844355501038374316114659866277485552499348262781221 (-479525827172120434942161/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318721389802383196430584334027754830003496259215334740908688699397393458120893128516897292887469953284609101099652276191843794110371103916791607042045963077315895223762885702660693276421389350154314808944439776982236972249951799070147697932710179 (-1911340205169930092749131/492125000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2438347667180307956610537217698292093884658894786652126022208520948398926931327975105612394246153788176948858331275878088988278413456198144680293310700724946749174132610099450633662431359744436731751871065501702716025037640347537446072823369785473 (-377371848932565735210219/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2489256186184012414569581609996923525819978036129296292085025753767639168589546407903141154071965687699522939786438540963356447882961024668952641262064528822650461680487386569912272499948268333298631850194056692607870036117800469689960848342515989 (-383291278548970694878209/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1400752996406210644945847576979698273466111254021632831139469282256357609502566232539950287447756823596854275018276778359317338427435335594443427449074820125409161030278061124108804298914770930881138495788219880157025200435802607303702362446188815 (-1472358207362463841831197/393700000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 525 39 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2620380554158221209155945262384649197210548419311883473326394923288199488332566186880285739795746859823007711336852321548311339801004333830841057076345148589886027267441076823845283498675510206422907176102730024395187093044511476834837632709550372 (-59994314020605915659553/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992122891079282018414970136036236401657293176263322508574475143623583330608645610165617709097458467029515985510182470174039510604435638845480373053477299628614059277920976987664849995409209852600247542564448647843468674144306381781742555787252005 (-1918388756591790203315379/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470754306814279369712228245544482009058690651722455913589631825584618093852697803356678113523916111589957577411745975370461005899952824875156556995484238687533069083930629480884893066906088133903502108832923850505641444772223710814786139997319459 (-7641361491709502020637013/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1410052480222391322692895785353016636183301490963472212572526367605701826053360751658447376183383063321849319977532345759757778635875410569280487263864073691330548031094722036109702301975677076708212417712247199779432437766861677571376802733576463 (-185778054015289640667627/49212500000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 525 39 4 :=
  .split 1 false packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 525 39 4 :=
  .split 2 true packedTree66 packedTree69

private theorem packedTree70OK : packedTree70.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 525 39 4 :=
  .split 0 true packedTree61 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 525 39 4 :=
  .split 1 true packedTree52 packedTree71

private theorem packedTree72OK : packedTree72.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 525 39 4 :=
  .split 2 false packedTree27 packedTree72

private theorem packedTree73OK : packedTree73.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 525 39 4 :=
  .split 0 false packedTree20 packedTree73

private theorem packedTree74OK : packedTree74.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  exact packedTree74OK

private theorem numeric310Signed330TailsG2S3Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (127/40:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG2S3Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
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
  apply numeric310Signed330TailsG2S3Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 2≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG2S3Grouped4Support16

#print axioms solution
