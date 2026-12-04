-- Prove2me | solution 1 for Hlawka310.collision_cases_Split35S6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T19:47:10.295278+00:00
-- url     : https://prove2.me/submissions/c8a0f441-38bf-4b5e-a1cf-7240ee7b9e5a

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
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

private theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

private theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords : Array ℕ := #[1196028075242262867078358527358563677432385559390347598265468250691648543629981978164827576503038104235573463859743747655557911280972608742646953895748876999054058454788516970640471658220918544214195009769473942748927100199111668668567280895239763953910311169185061656905198963375779847806449800666680330960279691551036422386324010362214956933962048230535936938527250438793545773647686390828405184248228008137845325,
  1139244144928235738287390191777340859538717692696795682262034856129601307435218202530768519648975848596337333950538831294918317154753146833627556953857661731127819168260213425239390172876940074893861351072631132869830077639493422695913028081878660460685151230801522460199522595256034890977918912033533022693635129537425293210719677040484681068318219410754266769436905121069897359612962764235094444619052380096521628,
  670911141103755226084185171893570909935524420101457625848493859634809802805189345407300306647598005384469723314592896245016831181055531010279548961811597474128530795099256745615621605996756985692846602743462696040515577197910404695363241552109602513449910374538487369536591517967534412020636373814896901193230848723709421006443772870040406953838445350119287728446788076792477190587600633234097684295001787290620735,
  679225323621575474055517456820526003449074965129655762335702619287553094261750324797079504095256980228751825261124229588417547205260608028817307561645774970140224425889606996097594150003641506900666084131686922147679352506596251783431532675804615841480270894322324264381417519112726637511059628854314170886423459174001434085969937321357559608014036651243326331454686923390492777783819064862546446077348974886112270,
  682120969225228173931425631654359483136079820078683204365571403115649495210617202794982411687962749882798958346828607534212731193026123857371394279637515084207681768649836953657997954500085591750712997686137994518568214159654159122399051488568719064842986171205253662017520036035695600868495990818351039330395869108340285591640384787488738152129556491922117829207068511829895123587060836417563804547346690059762168,
  1211839653158029925936691961978692656840317828479510928324706407802646950722283847090879611757063571049262584627407037501998548512711561061731057607012364777794138960322341722703676573453114629633118656709650562759443636311670142588705322291310236004755447531046284460244536343338389454512805240784688376470296531983779639710203880204873973215305159585720937548837863360490944534466185064393643947431373948369950093,
  1023297844974827511817658411988607696774012105285914755127229036490371701596355115933446591528687853562257035525745766737057080550188520376685932605311582904909601522890714716426622440190693502885809408352532189157896976449276262208025411795496856415422758506979107210702063552028628697771090544738349938916933491073521002861825985790594579827872599730218558950357385368612347294699018039054069580980026056481106816,
  1084888885322528954133330947094614486112164150885819398300855060249936450636660717306113487515985108604555674785688704106817601568780360624562198917898048461152615573267548960912370611583273931323898363628268244810339371035987585169391040515345119882466088812910813261784699431655198274738513277154629664710193834745494504538715242586396019191329190685905451681491709261880540714251247177881992240574611295833857799,
  1134887299663348154014319280114570669855257910248084195200429628513898934329820530790212176778940077586872808119473413765202662519347775030063508258085962621084030716012380957121758532915662004216427133472087424762810586242591213729385435200994547085843777701458965054090920158682358682219777737845719588129982499355352662621954471292338608365234228493125955909622953944409830603395800019421017736752788787124339813,
  1164735116307916071482148762767059647621520041182380898624587913408451456432131286466943200157675498042156366643566968321658194168488787287300330989482768139998846538563563787126648943901335938055472650788224505627192140341259611817497252395319762981129085590804536211669542244538608412956446647746766750869826970823665837446998992336693904996995869457604880175185152428219038141489028421423724968802763393976175945,
  1114799486571717361331723926491826935359675317815924274365129228663374782411655310678459215827380010938812822101986108930060435547139065257133835319416218816267801443434906387122754125111684539844910132608225801772137385441157521502557150273117463019330228012131801043394198964969209549604920374152284866409306163680747756333099468021977453771210490446067916218278560350793936807102041245844744167293563090482168237,
  614572363646457835361136035592864251438375047765783693433839140433315372785709256977241095353194339207623502298152078791271676146439967231096086873418726047346526590436425515755206767672376021161483317392311294425673407179694000907816060830374619929966249020841910721821761395121992177916767095072433259710208721665210180762071353964513584081804285313727925333974272605006410486749220995065424779642402432778719989,
  668420583822338570428576513015728634582064948291284194658549842899977036853138078762340689769634184466454748209202934236261895726710168717143928794513693579367584358095373042256135795709171717366372439746865350766246066578230451951072460294868140660610520928376180434760275851260813232206418038410959283993265481048904384066016748062801896905936954121833521071441921231451500433579000002200330301205885660244200427,
  680911453985298847674739623276749303778141221080706881522296715224846242209571160441057461461216240287069781998464512897565234152431665333707480055920203745730364243705481858162915809431506733577638892782678672925721557883834942926451406307811371687112900297566087954677363754862649286686250344692241610543710199598792731358215520274660619370144492618335407217504340155142082698487799950247519034714084987435568145,
  676915565992019676733233047756851941655047843665812988030413202215995830852786012308705567860338021347156463678646405444959981519887791982915891110162036921729180974735877328804599090337262796156676764428211898446664988138394673481063560194232160629600742996257289504888440179289058848893141174374343229005879101978630554297328313547049479905710049535909565932377442307603644544441591396110541297167998050380363746,
  1193661315658854191623812597349665296995705117541709526775178568436917383992765279470124508892148112748563466151300285095891417366618840996409639039191863897352651485898967424202853507167073287143927120223981071215457248150377177265813711793432417004068249835860566036708510896212421111735552087708380634625420772097906100287867000371245718239452719602674245915919699069072077889287352652831072436728604157531731950,
  687391104541622833910534075880476772641932966884325303329351334890427324307950725131509460072187592985483033114348930613814790375090668364352717549261914011563473588321148554540506311792024801883284649738927781378753207788146411612477306009571632160196827850282370949306140555491919399119512500400777091881229866028161110360771403402305110264698255826960713544783556707425381343423639831130036599979617960754430118,
  1041896084175928904033711629559458848933401556342747528900626059336680492264480642662774578379107833536597462002285972099840869040016439467332599369913770332464504572505086181804223101911676855521756871664510918320294928714891016973005089186260048376535466497119118526010995543484624058130686410825173001548948702297375727856700319553628290304463380645817487612969403860094733178659772095041821437686263357843494926,
  686759642819958082632186972065984752566343923269241357396089125666145560119635883188392741932707453392590731001008775151864835214093580720497236571835251042411009791032168163992868810545311688544582410130747140445743651902241345418299685637880941695795391554906551355845147862871684703208150159598468688803052917334222810323357683775627250425263821384627803358404291450894457891558315905020655519454206385025738655,
  753750125382524834931341043248989207472939751589706835350020894662187633069761206132529729601752607541147124710967842392045836902627425240355730909807795238694123426100428225092075880220563329520806691723000793012972531404673027689877078918749270794384199084833887667666519163226108872797625396237238498220279285336957805637265742121650555501474114977118571719267544722477058722079181907906486206910257026300007443,
  749656256689790921611078438505896055065917611396145130096121840660832304055771835727447851390465033132635145328991548073918813913823153466702898572231385758900020142480075073518635615262793866433767916975813430935442586376014080008065870933766290981782491728161603443721064705032339060701613340347987551681402602174232506501719071571512078088899026163442064693181579232057488221135495641574841293204527112500615385,
  1228708516314623078599001462539125623647668534316190799001717206496113171129417026569911670118379162737360925515661299375091241490175375527146423486103678674412900111322136938785504534691522664233402941865392710226710126713371344896015119828205846352562969639161803423285037304707226763068167671129490779354427418573238209027871240551556046797467632040944890353677000621941960834726106879643262750168407748111458509,
  650940675238359484187608078475463636397205720318577806727740120848015146043089873149963154420261250697681281680339010653014083727527604071664794168423492067713844667589518566926964115454028133133060669480808022654158672105078237226112315776570563316220912512813731799258853103114755105696866875059828445858073171640708654495124972032588091471165450125935016241171821234218571876271406009875523433147783622556623029,
  761418069722852667923139168594956314790466578863736934619253894724288392725486625349532107934176821979819624914530217993609125749088438469737540786442451359348784826111899099625645118649375829210108458637892205040266083995351177962751146634914866197371766959652017139697074143308140739998867661736600422178865896427744770823397448505733097990493800290073228107115280711425170950169284213044405681893523587057188209,
  972637522279560075837987736836850098570723327758158017307009905261823047135710669174171672181417155727069854298954911936424347057386490118138714341515168538619275648581194411135825597238755829192795312334136031143711782563897881609042676952506583731671619722662549805083874126812669928820633666071506557083240854973275822010213225742637350603256331588514008946211076931153053735933933404136711857394426357067945779,
  1225932766175362499566709114043116933107707785556199396339890925997014105826429699169892502836543028552469613386907519832270303213796877703450047410713162528165005156188612199135335734926935699312851774020661092016838928593920950536393011717500180889637925843350883435385930211916295431826670369985822878327390790139371561755055526835441825892013855932242470255610174116016773289136094776449793717942759877559457826,
  1096290837357645522922372251015024570518647196225888835677820941210121661954511555671262639811877275840676392206506730280160045001179376380561652931241993359549166398328875724470136483304237924052755221018890198569070922799683887404991817226250534144273589825875557742295168489907586206885504809735865937761279202295348457483568595439683665444812082484711453206500602802757026488824848325445638784901858499803546693,
  735191421561782479548655259942512611943143013371696780560257774975501852067926151664561914622802952207032955873838784576659461053801664912031758539876714230055812038368205958093547502167734553728061163845607772519431115886036711654804782386722917597050260533925005226024260247303019043352199582109412765576012493601811974606367954581697205528955369599705679795281493534625367762063856167817725161282463077651932428,
  671212597528099544150878351771928483290310799288399933165685422299927356628155839563924408210878685096288663855823726061544087174381062487554808867786904283545238573437523082570554176373535676456959358388596466461867038950785367748517093394336818139165534780486002163193353516416387617912101800495661978815904830371861739373131815099619289992639104306084492792915962221299379007712387138118433639278640676245578224,
  852067830918960472980594799197596052014311409146537080427316959100982406248643944337523513804127155789405644546282204047454269172076374573118259969034127534016299724193064823034628716523130615566646984837810129996805904415503178930097118340999073474382710117636955021212776220122498510957922190247817293332522104400190666921135481080893936016112110914444711764178243133350903988372574997125125652926993277442734316,
  860633502463107313662408288014066391873279992045336983892265308860295522287950589743870991741077051810722654593952553858494006076372837478218704710412114240274465571468388451655010131013249691727992076550820292617426529402274746073790667629807982649800148127659884803886155996438140306979681050908329125251447177711113370801050120571445578666993372718747003906959662070571240238174196342269942541298794705510900230,
  1149901526660480908202618147257181796037141539457058596957392272632307905953136601143366068528369078525544235176907633057168679028324851478717217795404684834244612994564699191555057327435063028201600172040836883123430556695032867102649898213606874477045231537550497184118301470199318637291210052017627028715988303470929984242242644763731982497725013005293422144429043923789562375167672693381934100511511309340656922,
  661221222885397714982198645549678874128097794492712395428757581195604626882347666781161945666102193256778162686643862512339801001234008343700961636950329863872185391767811602072792732398263124959293076919404]

private def model : ClippedChartReplay 128 520 37 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8678004648201/10000000000000:ℚ),(150227235463/500000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(68824027301/400000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(71518301931/156250000000:ℚ),(132549331967/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4131535110701/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530469398747/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1510005443538770154929758198905700702733771587400019390384759953744569772925844038129622878088074506011241854055651631335038706322393392036124568007104568975829529561409689532929628339162791960529392985929077142498498810233383178833879480626258176 (-14837892620918810172207279/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1932998935496436886569420359160981524022599304348298642453652953968532617321594737079194476669473409229350492566895553640869890624356209062333716667137388064464027320923571515630453666672984682720090905136302844517095492388843008866285582036328707 (-7465146470628434427988023/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2549319628534746054742410201050036217766693959195279607526037164843287222214409587806177208519597408597329677495963187035444755355118725096771759526250844003244291025714560313767209189741790009883018122303024852470260931686125047499259682274353410 (-746725437362162538505821/194525000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 326772299265388009086978169432202868569633634008948808704792049625930691749803179133063249022708001184053419053886922395580084141529619168653400491697086826890685012401953248759570119517186293208928913086286993593396875764197813385454345630195968 (-924739874563836956071593/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 789694799336669080034030258149934741343922538393880950667224332373931776461595256063109111519652153355242028292642322008682798478592751522529317602930501654257804981932359106003838567240141322070338006698087963841829503617513729188859165752795398 (-7436042488609786572101349/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 580439456920278594997940018284669669621706780873066326423265241455408114083989609355964066429510399231996058866670616663702961790116802927560925443924491981769368202531040086191092757248677861276577980399538867881446940596245870889371795653075202 (-372696278019537583930431/97262500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 7235692526258968411088709704456453056375743358548109782527482807116062189208065681321278860448411909273796440712494473510096953685744834383863385586966389016760873147358564398674157826 (-3711561502357365076662033/972625000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3139901264923512272155181283757401812136916885931684626494420203698725322980862280215317698048238437395107705429379111814657646254551029358695644460389508249064281775346351723737680874533505878916979984930960818398606853681013797038647172288622721 (-1474351043004873663393207/389050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1385948467596266055721400370524481670760208502174579578529801930834836095989434636175094557450888813045171453587542895864189118688630248685607843586862381323367346310494883560747899554250853778364033209956149701981162505123011947438218224979853571 (-14914116096550249223708529/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307313306051561271741510413722380492138718381018678299272237659686053441420125760517941413173682479146161714814085307842826048640663735674491599734694239340369504204527371547027090189548318350938740732611300810005059466395296792714180171631411329 (-14819906407494838072446111/3890500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3232589009764365979599597579795580591697947989318652033361318553242467639409261140594813111463305031731126291126881799660468948197304837357975447554198380365207011852087686958485385684894857689554978308804825610724335801841213844459215938228461697 (-36212675497144859278899/9726250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945771479746305280352390902699087326909613395413459368138846641602622723614968010771134702141288641228597007231809937242867502696975013800917660754371548761212961371267369648359143698267902745727135906351401309163051495265491510388697153531613313 (-373594557654740119492551/97262500000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860781514770378048332972086580314288163984222267802579975675756232790874588481047634656817958779508353689106120280918821443657174459442602713213727732576587610607154562350368183364559615281815454278103416810718809575327549218362108262820637257857 (-1462420953753924939591519/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838923424849289873694040721060868251379047606086297819201502108551608233097434699160687908233315983992504907211527906636178126123772790716106162064322187785257616328538140416386082216830385523812531980326370393561754614333698022501327692196487427 (-7473164971365302794708329/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2564856597055052543249984710016280028602953718061526851031206065191183319532660220178392565977809647913281397196758551193522195316874971397603217369396967463758677429191641258532295879537736409070298615131834762327590964505445615713245585103642755 (-1481352660105985722553149/389050000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2838302387864433587167800706948962687756081565092011953384829056710488137522323507285858634003555703067281196321522905380764102651678631290357882971683590721199885044174912352160187914277023976724712536214259342442323189190425931726017585053372545 (-2956927926884817554454087/778100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1355374345121874205627467089461984702513397794269590282328486953272722750484070519682685628304946932515393518762694833001874315530037820831284805274183537214236253820622209660227888287194051218486431974390589892719380181502690177790267848045658374 (-14898706566011897105666409/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2641018553719680508272970189523275265825209004594256920524735086394402034128188252945973993591286441218196192964245089595531079232732176855657404144032289438991271528766491753556472031572456199674086599699791660324044127316663840410531554430230787 (-14888062004159642266766937/3890500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2968696920821419315311271230651195867958355901059689354348350509542724752714666169359261092887156463453905816917835911153302740887172925322599110105619806320458088469529846275229400002099315520673760462906596961624487007154478449083502248380760193 (-719596937203766526566199/194525000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1049986499095968882956368507285827873899916617953202997002999940450416718731808418573036866109729388268073151280289119458762051721625859474456934855372883573390131811503292154609507044565548854922074089784643730036567282771981392809360059869372678 (-3699136887561332220441723/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2980382564021178707841954986758492426888904759003179058021424088078310269529685649219819248131818848224529909320654308168331614973429560941342171564714716341716128883663373307312240723304493916922712256194458176536173572360777420682529777660682369 (-738181845789194042386317/194525000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2585453572699590838132344550676334547401876631805361063657321338406678574088718493814095755539500368278407800245002554488664428421408050316122516945631955974017881029303074362642220706664418906489406284614539848253887611211310712954422168307200256 (-3703027780979105494669077/972625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 926747865643512553466915059324969540388266230272800937861003637366004384590186394414144795294102624654189095195386221418887748094234622207834183857762890144787824512871070699845173650803281277585512967900530311386577214552442564772259612376666374 (-3701593026784400766607491/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2744785074306107877221398701581396997747386522713093675099388772802935144267638860923149432392778198509412540464631640414522044228499903556305587935297120705636077425069159312313729289283007830785656788324518183740746110864696377131310673225167110 (-14833179990231518092082661/3890500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2544182522493633801681442246906043815919371970648826834115506467063675368184154171883606766315923367428907423673835461262358174861717179861846331887209692698891110449094341841482833425994817468903413756041866650985964108094520362692609103855587586 (-2985994184499782019523839/778100000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3210860607514611399667578503046932412339641205568456715626044200906494088218125767809160470856184496026651152255258441644433596964908182906144477161152835934891263948443812133693319702340593891359093917714437361440876360232219411004613010263740546 (-1468441081691417781263691/389050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1345520530512097711305254683730173453642964968891663315398636672409083195575877564097371886798739596940476131051074609917282906260622843203758708517222028848309195856185921851697583229710396315172687614721353478669641830096715876432926081612447874 (-1490122633174401670448433/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319373686453062602257199816238816513810975858813814950964317418269313636790878366043425377615501450152718909948594477905722857941429075566511543128007141910686439563868891488225773125501141917029738079414602458593944477772721265161639307020890242 (-14873948219967650568269031/3890500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3230045891572301037724985363772636704495058963069103856797622310784937320803568766633690027057011594735958283672415478047622103127690795285885650744300217979153170806839087124072542231988316506904533698376553275018995733788639795443868994984652930 (-18092093493025368434637/4863125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2947453720809381961733365428303100577808393812983234189464187004332239575696705202672436430245211621779574813417072300179392774978980218990893803055157634584001416784098142103391615651000550037692486359618457443913369809273760859164440066081865858 (-1494393963519514761471021/389050000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2943043011590551752964289443745566198963625717329378642546276246068329713698541991826249460756321940462669613883862634894164642674393128337166432876327965516330136652971975733480919170299641878588975237353755363479302771535991640836513563741728898 (-182638321162881500992641/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2975027132601251817001363888570701889634732680150208182895346816251095228722844217260316793427039018231714317653981956548715806447306397056731171794326728795491668057600508293372222292144881485710454812453278339657254247815889360418909180417917058 (-7472753470224507230951313/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2571236636614612656275977227852021179768268860861630141684632566951904686163927212275639727436301428694613527229525413208108750587648002671103942609085059890405521363503088245625548081746283295724031507359492160382173433495601264829390756593111170 (-296311383627331810765317/77810000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2857656664412906741378635715463539792581731751351662007278596741345474370794793535976824046557930038234210203673335795073766119635969164486626428827086467959651485298796046551197265248587836416809783003684205642947973187318262361504126702707441794 (-14773965184755915435908379/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1390000510570015210181723748734533053724243064937472058678216391887683281939552941408197305314556704215028734875893986667091372511543182523549754448313464056468571182069142818419261622510404914816639526638154245639748300962944072445528454136995970 (-931059422407512576483927/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900834297901902514800171172319714785449451017525814078513921228135483737348224489915930489707048847359802951212747721172579007833315148796495832301850346213312992771120666499782062137736058782915697915704383519136299038975115174206386137509048449 (-1487363088042490104105579/389050000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2537288498837183914188793381868505277643230693814604201485957836927516801163449667195664522403566101358737450914326364210121320518764137560435491345319648904698701417859046569761589494654831682923479616276440965962370272083090538094353156776022146 (-3683380757631140858739027/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900000182320820236682450871583076366631765160531789753369678201112935989403784190059597634139830767156693965246530671735633755330570478525459688603442211638822042108533561182963499816187950382591955432440265264423799707806680234032826594120114443 (-7459379947864861311235779/1945250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2374157557397425486769061702132197404705427983541671068818980054378936600777999378618863131392312098857490322561258094972133129442440060361379291204807452988033254989476290762898363432158677692812924659420990343312611957008559418091220783730249858 (-461957363780305983782673/121578125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020559144869375432691948021714766762103599091402720247360101509315075803998581099711140709617833126699827983767799480256102660713108326965431990013795313743320494078249640337476247627969665256314666504222292446476129859306789666072396103632175234 (-7402441520476948914485493/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419669386641899468967936699798856956440180699731546038272486161796343435479288905347733787802914209228544993074663877081420807484963622427354968109259374844715587825760032675965984561768021818645095511480391216787306614574609867465935893997162625 (-29759857612397130594231/7781000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2074733390732995721267336555336339872971644313950850707464279154785735127154385848868827593876213632059345628614390629666803914364031206176446972812360823220300662549919762849209824307627078707592297206737974250717460513014495416545176212499431554 (-1494087443210531425984053/389050000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 15 31625960602344595874341272812245130667747445051871105555343044165843934016173974892156714314993555045763736836591961633751847835263366830763637152439267132368208904338528676937301383776110668235605982734877617186315883549462630665 (-7442899498559557131189297/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1973581356930610197360529134537845666649696114019159900603966127092809143112049546018289245765029018914907539553469568046126988945132428104548783115435266280558835904411721396382345751387077650468107895921211373832816637275883004402118142872985873 (-2983345059275418373257741/778100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 72287007495901284796797703953345966789164641172804676879354593043853041875456155781665677912534049637113036128376228926538596900338182010699558297562549381028951014185110157204307129224856548863375484196977511300394021381798336431353066319610126 (-2978121870293789349360753/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2951106828982139129041560944610880897001816140505618458259496140944101869038920867134648815630014749529452634130805057401495329194855422641474494781644193709102310154074281963087454244954747366875029743938376275656510069652295869214237048629567759 (-1484411633550808657619727/389050000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2415154281322104825028576549082727074716092521293382507040201777321730169964947919982318560504001990301470648689836661197022493028482190346283393671408064978225014367268587009856278849413531147390545625152339521969400133340734060383804122415964436 (-14948531015063671474097211/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 61114246901135238681523232553823964152460362065871083134058422250419858929765505780626342365718521528166003809275187597303783563242788686893780425903568476117012868296324967855941342721910391632607793465633986564374 (-745043316816560939943297/194525000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 198369549103980865611846289941690419444374995952844309650182004531091712491661545590757171011065543649043966180788173379734046029515881532377810592351878724564414268109463921403147538829846478144673887568289253262776431701676679903827311560040576 (-2974964662284494184251277/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820482443205120361018353280920700160061569465838467494743333461719209556423891437910181768124186178053804413340686156156311391881286792972171585677001498249491786170860432067948049614085141039474906467241512959044361055508863808593296827121041683 (-14884067523095124672003417/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 494867421168836909537411800682306005717096595738315377291761309283779649605149902216693646144717236366170654061389877072531355978576055067961037726363210525861458601115450105061695470370375673316451632589771697058005187287190569826154849687142675 (-1854611988928339068697317/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1739882688513027989247901562463897012285010565943504388299276942420830597348963205082243269007375499406418906808811705014730352182419757788732696692364301730904089682102038479157749072269532266359046910004463497014446076125208436223063810613694740 (-14838410743591054110920541/3890500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1718110761840940058179475535447324898739718031837018186993663193562162886600662921182524289992916950327393681033509485442405408286153534264100678375935106547280162035657220085297789992989806079380790129094982666827901281040873153448677626055958806 (-2988803123637019064062983/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 9388674153590161903132344536976294776943960766671153693793596922130585782996941492322301099337827478156630807977960802178442332346632469403904357625830306319885539367941380388266225942 (-7448208886319718683927031/1945250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 754873412137847132544382799743356284766211972567716944182915850690408290632043077601076848863650044198482639289261181584726445812509650147700490575942193828816077402343850185510296491369615649299435180339088082318530378348727632442982797522256147 (-7473499947128408136970449/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 502054863507266123612003747655421050899245988024677913193087345022244430615228844837108805098275596633327067244798171885159149585540583913713066864430611690916752064779796286110111379777019517654753970408728207029395757319784113779679108358766721 (-3729083940181588774214613/972625000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 805974261682849406243545882560416047318768610541265706330998106561448574553027618944223533035245587332453731750595941066884098641791847523055890621154277629100321345428532297172124031470174691431783870703208892105897495384952075575491763414302848 (-7454460655601194857405687/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 712038530218860376976169196746806408694539892848911090882190619344239989001835454184874970155669410309927239041700126862159732621131872258582576737262591687039327543369856588324686053131730628043834935886802080375139758712282176820670930486239511 (-14948458158020627219018013/3890500000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2116365633736377306871591254640368191136935444183764119084349924752309440008339204509937899211901199577550541587293364508708215779491272195888668564114281555706858035103465584051711870076346075543548261842210728680327547290318474143457003366719746 (-7470740902874022144502473/1945250000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 595973508184270434068194784003276486986055658276148754267526110722566261232128873837671937065326587528152520373640906131116235625064553229859020169559705941414227442065910456884860812782797373417811268299682491438630924851272994228083317539533075 (-370806336154195883480223/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294264195484316250618172691662737056327926349516282830278519604954563268735067714914427901159769028842239067125666294331340158360118124335219680125074905958068957782389477463793140691573470685085362051401829942801275664611116226351391124985413910 (-3695757824555358132413553/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1141350017945543324696141984962074045819288952010669168344856784392741653512128648793040819412662225344370606623887614834273181085004023226765396832856651079868710883690298229981449090054846981224391561367737318233325875481341336771631245825392909 (-14946821500934362347023181/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 665725210848939768643962266942569745380394333079783607752128666512046011078465194172857583743808196627842080597852657801934314785786334302824109249273178968395308667350505676138187425937457665325649733935276077891989407056697536853062821981331725 (-2967175333258593783093351/778100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 771721531089880828081828089971099540771821387578573628168919010672714542868258761857399376417309428166382457786974532732475303791397458127427348395048357703061370438873680688320438230255964116647913135869252973898825532396655529991989219428790548 (-2976377835109450591978647/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2914518912850299422361739647121080692747638004458501497216637414166313327767131244017478280835685122686028439161523390028367900787577843383618423979131365758883140611349867762817770416657592081487182473920103463303334291714535861999629561705210132 (-14825814303095834931656049/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1097110320829591963970937225346321998607281225684484640784203216743128094100296895796075185538129947310242698632302309694931704695213348883700122546558295552583805679189600449457643356385131033568946778852161338663615767945109811717965809383842071 (-1863867712901392840553163/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 604861945376368421179774335714002488765791491800680329800916850331771351052549695749946200209102317806308663225385814892949516675510312547996442366266511169498941272799315725557966880219992267626292834928103199074486657767965940871959627610431617 (-481772577186361313365017/125500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1950625414898852565769561501700096652117863146517134821588758303223480884169281767453391262938753002070225756691802202752294245711592875839509164352311451641158868270043035183468429591164449003089791938566610887425429799466403019948624825442533645 (-7469795311773859734859329/1945250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2512510131157670765893944084809586096702867387066639983367508612819503915409379131495730303944448884782592036085900598911391996935131931851551465096952517516230011276669761667630582822244633877580947876131306317508066812368855076337635894690168963 (-7474264599966371262503973/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1222269785236550838228776613880206841305244162514977759873217183345465679586604672429984345366094091128895889806891689421767487825499184806227764690488694852840107639053335898537430431578497966943319809860431966599062892133602096047431555621675278 (-2974695088460929761434871/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051985340609950164714958709368487562433033798632107553005177413318943523810037491718957794850937001324219402560145735388086110241790019303790698316639561566563458905577815763651619339163422175194214433005013255675063459471977349881374568125243680 (-14945887423855677813702411/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033383901867277022619851758133681171670408447188229349138933476898335165727342202551041062080925853328674285803996079687385723548213621443803732960625599076208167146784095463695794336623595054295249786502078448347918443798840786552968023256957059 (-295853282216053990745853/77810000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1111027847438375425582858714773617282654563733923365826571725207186867246461920574212260087964268929600418364551495268391620382539104838338962115531914058566131629981033648869144353369305640982222590394127449821320844828536364105243694941515751693 (-14925276239919761616396609/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 957268227251539611128726603527037664529612960140205734206829606212168566911854848591768322293121435226853874503246257557451691668266818011067291670195163946135584750951340827765072526616320429809817046398838344371218352020892112183407987314860301 (-29881613618900899966677/7781000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2240669612729142779742398598256691387690881447410099785172721275669141639262276101213877669105456970805708004990079505244603342020854296476661640456377165291083198266811924764797353936048886661035712186076914448337356442818178339628869139646161025 (-7275548615727047215187457/1945250000000000000000000:ℚ) true))))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2066528372926405503059827718098085306423905528217733317401700082416104501461335906752801569991738621116217509734001277944762078941059980999762198905179818162239440753890348834234466568908561107592340306846355431046098137726731541282883837970292999 (-7473144081814841293152471/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 822622965328250253971582661158719744355805364107306144933928373046757758267165859707550804766615290888687367053808302671132703574431561474067661109973108992917450436036418827874857575639561003114695722986294963544233849846473903867469551190188162 (-3696645558934200802357203/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2226596742221618204336605232464806117515900930835169287265308124122562594820879587686668609424304530277734840851094090223791062010363471405864033635232871862224651235565671459140274454983314020455937723346395684626808473853312976296073963874758786 (-2954283355158431970582969/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1313655261649277175048432898969393474812015119452922882835552221773164997058483898922107072968727270634643957940602980269120182602075253902256926293573080116233143379715748109857794837535628688790318534506306798329528136237220659191452966923841666 (-7469081877973046029026639/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 510740134634611926245487043178189494538453145776174752926678213162874903447876335690789634874532238491591100450286135420209110232351929080846449041319867545552037890712192367990298198818648526261824463900397665331628871697171751291630258879250562 (-14859057427172982577302483/3890500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 693163673489338309245394234100491617561537555297159850109990988937337400068292183528047332345555986498851739193176744210120550135707981388639505590353971799527083312386403088799575961112007775776817152705801095582753693393516469893384634511393050 (-14864979065651475416225871/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2987321492587325533359442625659441610873654563546135870972391469879573412698730785895177066447848324403759646835817755968599332040545709872949186900618485448769653671237017754137415551338243468287992802250442670758738910001087290322952350609645851 (-7397157579962006362189383/1945250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1430250521065937256401365502253192413880171955930063572913655737657188598644887913298205914928154549406798030071484832948243504878859624033269765988822565635310684279408163319791753173122972304468632453069496699692710246705440230192298640667889946 (-7444633575844945675419177/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 443630919205215669945579155212566973368215056981438734472581268818683366397082089881105710918923484031310585955970490592550724543290254022590471893984060314439327620877783228604541369916828577738094149192569828103902749554442727555826353442222363 (-1488032372795641708808943/389050000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2197243439420934243985382130650956097763326391916075275312555278688780994248088259555179907258882481476101614626190981614437515341868266446598566288792881136066689325398080608839520009337312714073899306338147485114741845160248239372737480183894146 (-14927228829759949272824757/3890500000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2725872423479156494759006706308097440355298050822747760732368265718529018211377203363534663584343315274744988845558300687333683280207995690565169338408880872882926962835123779273693225853985740127385208479668931841022082600818353999553300743819394 (-747452345470169420122053/194525000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1177415797290970263025347684501358951089925208203600888695060833065539499271048777907846391456472889922312287890400378196364545648179292810830826690762937025790681079975641760716004394027852579857212892449156373549616058200681457323936411067629854 (-7414476508094359726356477/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1150993659866027079369919933849854477240212665464132136755490302265204369305628900369968402913307909094133937851244811799482095108290031227110344220800198813135067798180654700427362193152016448731227516849551677817781777850379197323318633482403970 (-14930788867489070836465329/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3032857779900363712691264462995823717265233850907164153041078091815264865873439538447374505022272663501647585799004134236471932661684961082544483344627821053830221579082417602650579239314219677639150157828210358258372695980371792661710274924376349 (-3704887726634548243798359/972625000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1060276625853265855555699928551883530106684063188414790985348432381175112132845430423423826749516942877636653925052892236441951688676428771767298163362573317580068630189055447022838258845992759453130464707729823296176076429003536436782216199381264 (-7463664568203095352014721/1945250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1003402994906860551395019616480849738158564961476119245703764378984130182061876331735192034355014087353382243152170138858603028220739261203248297379245124385654036315581427147741934965736805752551096774395315556044406167479319208779266386863898754 (-1494186827311903222279119/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2405549579564031594551347530106945550011872044503906773450003309416239457887729816655982648046929348530699774966022841685768239649297126649692538348104193833022917981431867001829744174685342187942235299742549614832633890125911670637168493430841474 (-289211115911229183671601/77810000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 823660831355954955266383574719016549958513655310736081165501682628199044502498528724716894308686630595942396127379620557453601526893536214073518822313464536885449971399100702750457920620829662502224080438664652602792189969059723296365468777570434 (-298374986438860556433171/77810000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 11 1034854538685947345315512938688350208260383551786237430746900132742154246074052997980502950051488852374108296048846793508302855918210731603962988286010106588777123094814 (-746603322441967745229579/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1033831723410297613926604593049340588729293678965531657656677451658960893671895775985633725619234577955809066799685970088600321119252706060960672092730748523029985165303596292447756043915245205669127412763116397551887040758507007575851775684792450 (-2962159410298380376056009/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1664602811179530348830609031299322153619053268231153204438963745433785689715101472824002710570744406873701749125161474524059193777730119603772033347216242404157911007562400816803297004845109570326648229663836225023527756353339647136521561434956061 (-3704634447578092919942157/972625000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1170991556088861733109427559431518246504658964008190173767591829265222996404873019235860835164161372547572032975052860060836820264877754703973365137466173029347149905556906969798619439598879902048921930648727440409334160020807708294282269047197826 (-746329463630294478828663/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313571312389444456065306370940980559922460095941527869177594104477978377578826805064084885212134480544974460863050743754061063713028686885230581502175262676683560371698744305570498875908908663174252761206671433039663472658817006108953794182062372 (-1864390723038530951445501/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 930965697335485956241165150632533035964947029815195128872673317098612199186844186763901536137307429320671995087230481424996407155707653000174029022630937712905740575548468725588184223169980777179233074635921024522146655444068383229330778910302480 (-14902533663067984452092517/3890500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 1279051910123295656614326951436070244670097720303986667013763149522555460192853681547695606646085118242825964755909524571434041582967279103106466928164697130717323141392 (-744064526285636445335151/194525000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤520) (j : Fin n) :
    Fin 520 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough520 : ∀ j : Fin 8,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 8,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 32 := ⟨j.val-288,by omega⟩
    have atIndex : supportIndex 288 (by decide) offset=j := by
      apply Fin.ext
      change 288+(j.val-288)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h352 : j.val<352
  · let offset : Fin 32 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough352 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 32 := ⟨j.val-352,by omega⟩
    have atIndex : supportIndex 352 (by decide) offset=j := by
      apply Fin.ext
      change 352+(j.val-352)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h416 : j.val<416
  · let offset : Fin 32 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough416 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 32 := ⟨j.val-416,by omega⟩
    have atIndex : supportIndex 416 (by decide) offset=j := by
      apply Fin.ext
      change 416+(j.val-416)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h480 : j.val<480
  · let offset : Fin 32 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough480 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 32 := ⟨j.val-480,by omega⟩
    have atIndex : supportIndex 480 (by decide) offset=j := by
      apply Fin.ext
      change 480+(j.val-480)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h520 : j.val<520
  · let offset : Fin 8 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough520 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1510005443538770154929758198905700702733771587400019390384759953744569772925844038129622878088074506011241854055651631335038706322393392036124568007104568975829529561409689532929628339162791960529392985929077142498498810233383178833879480626258176 (-14837892620918810172207279/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1932998935496436886569420359160981524022599304348298642453652953968532617321594737079194476669473409229350492566895553640869890624356209062333716667137388064464027320923571515630453666672984682720090905136302844517095492388843008866285582036328707 (-7465146470628434427988023/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2549319628534746054742410201050036217766693959195279607526037164843287222214409587806177208519597408597329677495963187035444755355118725096771759526250844003244291025714560313767209189741790009883018122303024852470260931686125047499259682274353410 (-746725437362162538505821/194525000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 326772299265388009086978169432202868569633634008948808704792049625930691749803179133063249022708001184053419053886922395580084141529619168653400491697086826890685012401953248759570119517186293208928913086286993593396875764197813385454345630195968 (-924739874563836956071593/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 789694799336669080034030258149934741343922538393880950667224332373931776461595256063109111519652153355242028292642322008682798478592751522529317602930501654257804981932359106003838567240141322070338006698087963841829503617513729188859165752795398 (-7436042488609786572101349/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 580439456920278594997940018284669669621706780873066326423265241455408114083989609355964066429510399231996058866670616663702961790116802927560925443924491981769368202531040086191092757248677861276577980399538867881446940596245870889371795653075202 (-372696278019537583930431/97262500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 12 7235692526258968411088709704456453056375743358548109782527482807116062189208065681321278860448411909273796440712494473510096953685744834383863385586966389016760873147358564398674157826 (-3711561502357365076662033/972625000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3139901264923512272155181283757401812136916885931684626494420203698725322980862280215317698048238437395107705429379111814657646254551029358695644460389508249064281775346351723737680874533505878916979984930960818398606853681013797038647172288622721 (-1474351043004873663393207/389050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1385948467596266055721400370524481670760208502174579578529801930834836095989434636175094557450888813045171453587542895864189118688630248685607843586862381323367346310494883560747899554250853778364033209956149701981162505123011947438218224979853571 (-14914116096550249223708529/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307313306051561271741510413722380492138718381018678299272237659686053441420125760517941413173682479146161714814085307842826048640663735674491599734694239340369504204527371547027090189548318350938740732611300810005059466395296792714180171631411329 (-14819906407494838072446111/3890500000000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3232589009764365979599597579795580591697947989318652033361318553242467639409261140594813111463305031731126291126881799660468948197304837357975447554198380365207011852087686958485385684894857689554978308804825610724335801841213844459215938228461697 (-36212675497144859278899/9726250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2945771479746305280352390902699087326909613395413459368138846641602622723614968010771134702141288641228597007231809937242867502696975013800917660754371548761212961371267369648359143698267902745727135906351401309163051495265491510388697153531613313 (-373594557654740119492551/97262500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 520 37 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860781514770378048332972086580314288163984222267802579975675756232790874588481047634656817958779508353689106120280918821443657174459442602713213727732576587610607154562350368183364559615281815454278103416810718809575327549218362108262820637257857 (-1462420953753924939591519/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2838923424849289873694040721060868251379047606086297819201502108551608233097434699160687908233315983992504907211527906636178126123772790716106162064322187785257616328538140416386082216830385523812531980326370393561754614333698022501327692196487427 (-7473164971365302794708329/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2564856597055052543249984710016280028602953718061526851031206065191183319532660220178392565977809647913281397196758551193522195316874971397603217369396967463758677429191641258532295879537736409070298615131834762327590964505445615713245585103642755 (-1481352660105985722553149/389050000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2838302387864433587167800706948962687756081565092011953384829056710488137522323507285858634003555703067281196321522905380764102651678631290357882971683590721199885044174912352160187914277023976724712536214259342442323189190425931726017585053372545 (-2956927926884817554454087/778100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1355374345121874205627467089461984702513397794269590282328486953272722750484070519682685628304946932515393518762694833001874315530037820831284805274183537214236253820622209660227888287194051218486431974390589892719380181502690177790267848045658374 (-14898706566011897105666409/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2641018553719680508272970189523275265825209004594256920524735086394402034128188252945973993591286441218196192964245089595531079232732176855657404144032289438991271528766491753556472031572456199674086599699791660324044127316663840410531554430230787 (-14888062004159642266766937/3890500000000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2968696920821419315311271230651195867958355901059689354348350509542724752714666169359261092887156463453905816917835911153302740887172925322599110105619806320458088469529846275229400002099315520673760462906596961624487007154478449083502248380760193 (-719596937203766526566199/194525000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1049986499095968882956368507285827873899916617953202997002999940450416718731808418573036866109729388268073151280289119458762051721625859474456934855372883573390131811503292154609507044565548854922074089784643730036567282771981392809360059869372678 (-3699136887561332220441723/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2980382564021178707841954986758492426888904759003179058021424088078310269529685649219819248131818848224529909320654308168331614973429560941342171564714716341716128883663373307312240723304493916922712256194458176536173572360777420682529777660682369 (-738181845789194042386317/194525000000000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 520 37 4 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2585453572699590838132344550676334547401876631805361063657321338406678574088718493814095755539500368278407800245002554488664428421408050316122516945631955974017881029303074362642220706664418906489406284614539848253887611211310712954422168307200256 (-3703027780979105494669077/972625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 926747865643512553466915059324969540388266230272800937861003637366004384590186394414144795294102624654189095195386221418887748094234622207834183857762890144787824512871070699845173650803281277585512967900530311386577214552442564772259612376666374 (-3701593026784400766607491/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2744785074306107877221398701581396997747386522713093675099388772802935144267638860923149432392778198509412540464631640414522044228499903556305587935297120705636077425069159312313729289283007830785656788324518183740746110864696377131310673225167110 (-14833179990231518092082661/3890500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2544182522493633801681442246906043815919371970648826834115506467063675368184154171883606766315923367428907423673835461262358174861717179861846331887209692698891110449094341841482833425994817468903413756041866650985964108094520362692609103855587586 (-2985994184499782019523839/778100000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree9 packedTree14

private theorem packedTree15OK : packedTree15.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 520 37 4 :=
  .split 1 false packedTree4 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 520 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3210860607514611399667578503046932412339641205568456715626044200906494088218125767809160470856184496026651152255258441644433596964908182906144477161152835934891263948443812133693319702340593891359093917714437361440876360232219411004613010263740546 (-1468441081691417781263691/389050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1345520530512097711305254683730173453642964968891663315398636672409083195575877564097371886798739596940476131051074609917282906260622843203758708517222028848309195856185921851697583229710396315172687614721353478669641830096715876432926081612447874 (-1490122633174401670448433/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319373686453062602257199816238816513810975858813814950964317418269313636790878366043425377615501450152718909948594477905722857941429075566511543128007141910686439563868891488225773125501141917029738079414602458593944477772721265161639307020890242 (-14873948219967650568269031/3890500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 520 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3230045891572301037724985363772636704495058963069103856797622310784937320803568766633690027057011594735958283672415478047622103127690795285885650744300217979153170806839087124072542231988316506904533698376553275018995733788639795443868994984652930 (-18092093493025368434637/4863125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2947453720809381961733365428303100577808393812983234189464187004332239575696705202672436430245211621779574813417072300179392774978980218990893803055157634584001416784098142103391615651000550037692486359618457443913369809273760859164440066081865858 (-1494393963519514761471021/389050000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 520 37 4 :=
  .split 0 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2943043011590551752964289443745566198963625717329378642546276246068329713698541991826249460756321940462669613883862634894164642674393128337166432876327965516330136652971975733480919170299641878588975237353755363479302771535991640836513563741728898 (-182638321162881500992641/48631250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2975027132601251817001363888570701889634732680150208182895346816251095228722844217260316793427039018231714317653981956548715806447306397056731171794326728795491668057600508293372222292144881485710454812453278339657254247815889360418909180417917058 (-7472753470224507230951313/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2571236636614612656275977227852021179768268860861630141684632566951904686163927212275639727436301428694613527229525413208108750587648002671103942609085059890405521363503088245625548081746283295724031507359492160382173433495601264829390756593111170 (-296311383627331810765317/77810000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 520 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2857656664412906741378635715463539792581731751351662007278596741345474370794793535976824046557930038234210203673335795073766119635969164486626428827086467959651485298796046551197265248587836416809783003684205642947973187318262361504126702707441794 (-14773965184755915435908379/3890500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1390000510570015210181723748734533053724243064937472058678216391887683281939552941408197305314556704215028734875893986667091372511543182523549754448313464056468571182069142818419261622510404914816639526638154245639748300962944072445528454136995970 (-931059422407512576483927/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2900834297901902514800171172319714785449451017525814078513921228135483737348224489915930489707048847359802951212747721172579007833315148796495832301850346213312992771120666499782062137736058782915697915704383519136299038975115174206386137509048449 (-1487363088042490104105579/389050000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2537288498837183914188793381868505277643230693814604201485957836927516801163449667195664522403566101358737450914326364210121320518764137560435491345319648904698701417859046569761589494654831682923479616276440965962370272083090538094353156776022146 (-3683380757631140858739027/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900000182320820236682450871583076366631765160531789753369678201112935989403784190059597634139830767156693965246530671735633755330570478525459688603442211638822042108533561182963499816187950382591955432440265264423799707806680234032826594120114443 (-7459379947864861311235779/1945250000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 520 37 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2374157557397425486769061702132197404705427983541671068818980054378936600777999378618863131392312098857490322561258094972133129442440060361379291204807452988033254989476290762898363432158677692812924659420990343312611957008559418091220783730249858 (-461957363780305983782673/121578125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020559144869375432691948021714766762103599091402720247360101509315075803998581099711140709617833126699827983767799480256102660713108326965431990013795313743320494078249640337476247627969665256314666504222292446476129859306789666072396103632175234 (-7402441520476948914485493/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419669386641899468967936699798856956440180699731546038272486161796343435479288905347733787802914209228544993074663877081420807484963622427354968109259374844715587825760032675965984561768021818645095511480391216787306614574609867465935893997162625 (-29759857612397130594231/7781000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2074733390732995721267336555336339872971644313950850707464279154785735127154385848868827593876213632059345628614390629666803914364031206176446972812360823220300662549919762849209824307627078707592297206737974250717460513014495416545176212499431554 (-1494087443210531425984053/389050000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree21 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 15 31625960602344595874341272812245130667747445051871105555343044165843934016173974892156714314993555045763736836591961633751847835263366830763637152439267132368208904338528676937301383776110668235605982734877617186315883549462630665 (-7442899498559557131189297/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1973581356930610197360529134537845666649696114019159900603966127092809143112049546018289245765029018914907539553469568046126988945132428104548783115435266280558835904411721396382345751387077650468107895921211373832816637275883004402118142872985873 (-2983345059275418373257741/778100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 72287007495901284796797703953345966789164641172804676879354593043853041875456155781665677912534049637113036128376228926538596900338182010699558297562549381028951014185110157204307129224856548863375484196977511300394021381798336431353066319610126 (-2978121870293789349360753/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2951106828982139129041560944610880897001816140505618458259496140944101869038920867134648815630014749529452634130805057401495329194855422641474494781644193709102310154074281963087454244954747366875029743938376275656510069652295869214237048629567759 (-1484411633550808657619727/389050000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2415154281322104825028576549082727074716092521293382507040201777321730169964947919982318560504001990301470648689836661197022493028482190346283393671408064978225014367268587009856278849413531147390545625152339521969400133340734060383804122415964436 (-14948531015063671474097211/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 14 61114246901135238681523232553823964152460362065871083134058422250419858929765505780626342365718521528166003809275187597303783563242788686893780425903568476117012868296324967855941342721910391632607793465633986564374 (-745043316816560939943297/194525000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 520 37 4 :=
  .split 1 false packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 198369549103980865611846289941690419444374995952844309650182004531091712491661545590757171011065543649043966180788173379734046029515881532377810592351878724564414268109463921403147538829846478144673887568289253262776431701676679903827311560040576 (-2974964662284494184251277/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820482443205120361018353280920700160061569465838467494743333461719209556423891437910181768124186178053804413340686156156311391881286792972171585677001498249491786170860432067948049614085141039474906467241512959044361055508863808593296827121041683 (-14884067523095124672003417/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 494867421168836909537411800682306005717096595738315377291761309283779649605149902216693646144717236366170654061389877072531355978576055067961037726363210525861458601115450105061695470370375673316451632589771697058005187287190569826154849687142675 (-1854611988928339068697317/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1739882688513027989247901562463897012285010565943504388299276942420830597348963205082243269007375499406418906808811705014730352182419757788732696692364301730904089682102038479157749072269532266359046910004463497014446076125208436223063810613694740 (-14838410743591054110920541/3890500000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 520 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1718110761840940058179475535447324898739718031837018186993663193562162886600662921182524289992916950327393681033509485442405408286153534264100678375935106547280162035657220085297789992989806079380790129094982666827901281040873153448677626055958806 (-2988803123637019064062983/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 9388674153590161903132344536976294776943960766671153693793596922130585782996941492322301099337827478156630807977960802178442332346632469403904357625830306319885539367941380388266225942 (-7448208886319718683927031/1945250000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 520 37 4 :=
  .split 0 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree30 packedTree33

private theorem packedTree34OK : packedTree34.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 754873412137847132544382799743356284766211972567716944182915850690408290632043077601076848863650044198482639289261181584726445812509650147700490575942193828816077402343850185510296491369615649299435180339088082318530378348727632442982797522256147 (-7473499947128408136970449/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 502054863507266123612003747655421050899245988024677913193087345022244430615228844837108805098275596633327067244798171885159149585540583913713066864430611690916752064779796286110111379777019517654753970408728207029395757319784113779679108358766721 (-3729083940181588774214613/972625000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 805974261682849406243545882560416047318768610541265706330998106561448574553027618944223533035245587332453731750595941066884098641791847523055890621154277629100321345428532297172124031470174691431783870703208892105897495384952075575491763414302848 (-7454460655601194857405687/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 712038530218860376976169196746806408694539892848911090882190619344239989001835454184874970155669410309927239041700126862159732621131872258582576737262591687039327543369856588324686053131730628043834935886802080375139758712282176820670930486239511 (-14948458158020627219018013/3890500000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 520 37 4 :=
  .split 1 false packedTree27 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 520 37 4 :=
  .split 0 false packedTree16 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 16 2116365633736377306871591254640368191136935444183764119084349924752309440008339204509937899211901199577550541587293364508708215779491272195888668564114281555706858035103465584051711870076346075543548261842210728680327547290318474143457003366719746 (-7470740902874022144502473/1945250000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 520 37 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 595973508184270434068194784003276486986055658276148754267526110722566261232128873837671937065326587528152520373640906131116235625064553229859020169559705941414227442065910456884860812782797373417811268299682491438630924851272994228083317539533075 (-370806336154195883480223/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294264195484316250618172691662737056327926349516282830278519604954563268735067714914427901159769028842239067125666294331340158360118124335219680125074905958068957782389477463793140691573470685085362051401829942801275664611116226351391124985413910 (-3695757824555358132413553/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1141350017945543324696141984962074045819288952010669168344856784392741653512128648793040819412662225344370606623887614834273181085004023226765396832856651079868710883690298229981449090054846981224391561367737318233325875481341336771631245825392909 (-14946821500934362347023181/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 665725210848939768643962266942569745380394333079783607752128666512046011078465194172857583743808196627842080597852657801934314785786334302824109249273178968395308667350505676138187425937457665325649733935276077891989407056697536853062821981331725 (-2967175333258593783093351/778100000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 520 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 771721531089880828081828089971099540771821387578573628168919010672714542868258761857399376417309428166382457786974532732475303791397458127427348395048357703061370438873680688320438230255964116647913135869252973898825532396655529991989219428790548 (-2976377835109450591978647/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2914518912850299422361739647121080692747638004458501497216637414166313327767131244017478280835685122686028439161523390028367900787577843383618423979131365758883140611349867762817770416657592081487182473920103463303334291714535861999629561705210132 (-14825814303095834931656049/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1097110320829591963970937225346321998607281225684484640784203216743128094100296895796075185538129947310242698632302309694931704695213348883700122546558295552583805679189600449457643356385131033568946778852161338663615767945109811717965809383842071 (-1863867712901392840553163/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 604861945376368421179774335714002488765791491800680329800916850331771351052549695749946200209102317806308663225385814892949516675510312547996442366266511169498941272799315725557966880219992267626292834928103199074486657767965940871959627610431617 (-481772577186361313365017/125500000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 16 1950625414898852565769561501700096652117863146517134821588758303223480884169281767453391262938753002070225756691802202752294245711592875839509164352311451641158868270043035183468429591164449003089791938566610887425429799466403019948624825442533645 (-7469795311773859734859329/1945250000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 520 37 4 :=
  .split 1 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2512510131157670765893944084809586096702867387066639983367508612819503915409379131495730303944448884782592036085900598911391996935131931851551465096952517516230011276669761667630582822244633877580947876131306317508066812368855076337635894690168963 (-7474264599966371262503973/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1222269785236550838228776613880206841305244162514977759873217183345465679586604672429984345366094091128895889806891689421767487825499184806227764690488694852840107639053335898537430431578497966943319809860431966599062892133602096047431555621675278 (-2974695088460929761434871/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051985340609950164714958709368487562433033798632107553005177413318943523810037491718957794850937001324219402560145735388086110241790019303790698316639561566563458905577815763651619339163422175194214433005013255675063459471977349881374568125243680 (-14945887423855677813702411/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033383901867277022619851758133681171670408447188229349138933476898335165727342202551041062080925853328674285803996079687385723548213621443803732960625599076208167146784095463695794336623595054295249786502078448347918443798840786552968023256957059 (-295853282216053990745853/77810000000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 520 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1111027847438375425582858714773617282654563733923365826571725207186867246461920574212260087964268929600418364551495268391620382539104838338962115531914058566131629981033648869144353369305640982222590394127449821320844828536364105243694941515751693 (-14925276239919761616396609/3890500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 957268227251539611128726603527037664529612960140205734206829606212168566911854848591768322293121435226853874503246257557451691668266818011067291670195163946135584750951340827765072526616320429809817046398838344371218352020892112183407987314860301 (-29881613618900899966677/7781000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2240669612729142779742398598256691387690881447410099785172721275669141639262276101213877669105456970805708004990079505244603342020854296476661640456377165291083198266811924764797353936048886661035712186076914448337356442818178339628869139646161025 (-7275548615727047215187457/1945250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 520 37 4 :=
  .split 1 false packedTree40 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 520 37 4 :=
  .split 0 false packedTree39 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 520 37 4 :=
  .split 1 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 16 2066528372926405503059827718098085306423905528217733317401700082416104501461335906752801569991738621116217509734001277944762078941059980999762198905179818162239440753890348834234466568908561107592340306846355431046098137726731541282883837970292999 (-7473144081814841293152471/1945250000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 520 37 4 :=
  .split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 822622965328250253971582661158719744355805364107306144933928373046757758267165859707550804766615290888687367053808302671132703574431561474067661109973108992917450436036418827874857575639561003114695722986294963544233849846473903867469551190188162 (-3696645558934200802357203/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2226596742221618204336605232464806117515900930835169287265308124122562594820879587686668609424304530277734840851094090223791062010363471405864033635232871862224651235565671459140274454983314020455937723346395684626808473853312976296073963874758786 (-2954283355158431970582969/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1313655261649277175048432898969393474812015119452922882835552221773164997058483898922107072968727270634643957940602980269120182602075253902256926293573080116233143379715748109857794837535628688790318534506306798329528136237220659191452966923841666 (-7469081877973046029026639/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 510740134634611926245487043178189494538453145776174752926678213162874903447876335690789634874532238491591100450286135420209110232351929080846449041319867545552037890712192367990298198818648526261824463900397665331628871697171751291630258879250562 (-14859057427172982577302483/3890500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 520 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 693163673489338309245394234100491617561537555297159850109990988937337400068292183528047332345555986498851739193176744210120550135707981388639505590353971799527083312386403088799575961112007775776817152705801095582753693393516469893384634511393050 (-14864979065651475416225871/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2987321492587325533359442625659441610873654563546135870972391469879573412698730785895177066447848324403759646835817755968599332040545709872949186900618485448769653671237017754137415551338243468287992802250442670758738910001087290322952350609645851 (-7397157579962006362189383/1945250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1430250521065937256401365502253192413880171955930063572913655737657188598644887913298205914928154549406798030071484832948243504878859624033269765988822565635310684279408163319791753173122972304468632453069496699692710246705440230192298640667889946 (-7444633575844945675419177/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 443630919205215669945579155212566973368215056981438734472581268818683366397082089881105710918923484031310585955970490592550724543290254022590471893984060314439327620877783228604541369916828577738094149192569828103902749554442727555826353442222363 (-1488032372795641708808943/389050000000000000000000:ℚ) true)))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 16 2197243439420934243985382130650956097763326391916075275312555278688780994248088259555179907258882481476101614626190981614437515341868266446598566288792881136066689325398080608839520009337312714073899306338147485114741845160248239372737480183894146 (-14927228829759949272824757/3890500000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 520 37 4 :=
  .split 0 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2725872423479156494759006706308097440355298050822747760732368265718529018211377203363534663584343315274744988845558300687333683280207995690565169338408880872882926962835123779273693225853985740127385208479668931841022082600818353999553300743819394 (-747452345470169420122053/194525000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1177415797290970263025347684501358951089925208203600888695060833065539499271048777907846391456472889922312287890400378196364545648179292810830826690762937025790681079975641760716004394027852579857212892449156373549616058200681457323936411067629854 (-7414476508094359726356477/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1150993659866027079369919933849854477240212665464132136755490302265204369305628900369968402913307909094133937851244811799482095108290031227110344220800198813135067798180654700427362193152016448731227516849551677817781777850379197323318633482403970 (-14930788867489070836465329/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3032857779900363712691264462995823717265233850907164153041078091815264865873439538447374505022272663501647585799004134236471932661684961082544483344627821053830221579082417602650579239314219677639150157828210358258372695980371792661710274924376349 (-3704887726634548243798359/972625000000000000000000:ℚ) true)))

private theorem packedTree56OK : packedTree56.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 520 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1060276625853265855555699928551883530106684063188414790985348432381175112132845430423423826749516942877636653925052892236441951688676428771767298163362573317580068630189055447022838258845992759453130464707729823296176076429003536436782216199381264 (-7463664568203095352014721/1945250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1003402994906860551395019616480849738158564961476119245703764378984130182061876331735192034355014087353382243152170138858603028220739261203248297379245124385654036315581427147741934965736805752551096774395315556044406167479319208779266386863898754 (-1494186827311903222279119/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2405549579564031594551347530106945550011872044503906773450003309416239457887729816655982648046929348530699774966022841685768239649297126649692538348104193833022917981431867001829744174685342187942235299742549614832633890125911670637168493430841474 (-289211115911229183671601/77810000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 520 37 4 :=
  .split 0 false packedTree52 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 16 823660831355954955266383574719016549958513655310736081165501682628199044502498528724716894308686630595942396127379620557453601526893536214073518822313464536885449971399100702750457920620829662502224080438664652602792189969059723296365468777570434 (-298374986438860556433171/77810000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 520 37 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 11 1034854538685947345315512938688350208260383551786237430746900132742154246074052997980502950051488852374108296048846793508302855918210731603962988286010106588777123094814 (-746603322441967745229579/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1033831723410297613926604593049340588729293678965531657656677451658960893671895775985633725619234577955809066799685970088600321119252706060960672092730748523029985165303596292447756043915245205669127412763116397551887040758507007575851775684792450 (-2962159410298380376056009/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1664602811179530348830609031299322153619053268231153204438963745433785689715101472824002710570744406873701749125161474524059193777730119603772033347216242404157911007562400816803297004845109570326648229663836225023527756353339647136521561434956061 (-3704634447578092919942157/972625000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 520 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1170991556088861733109427559431518246504658964008190173767591829265222996404873019235860835164161372547572032975052860060836820264877754703973365137466173029347149905556906969798619439598879902048921930648727440409334160020807708294282269047197826 (-746329463630294478828663/194525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313571312389444456065306370940980559922460095941527869177594104477978377578826805064084885212134480544974460863050743754061063713028686885230581502175262676683560371698744305570498875908908663174252761206671433039663472658817006108953794182062372 (-1864390723038530951445501/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 930965697335485956241165150632533035964947029815195128872673317098612199186844186763901536137307429320671995087230481424996407155707653000174029022630937712905740575548468725588184223169980777179233074635921024522146655444068383229330778910302480 (-14902533663067984452092517/3890500000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 520 37 4 :=
  .split 2 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 520 37 4 :=
  .leaf (decodeClippedLeaf 11 1279051910123295656614326951436070244670097720303986667013763149522555460192853681547695606646085118242825964755909524571434041582967279103106466928164697130717323141392 (-744064526285636445335151/194525000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 520 37 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 520 37 4 :=
  .split 0 false packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 520 37 4 :=
  .split 1 true packedTree60 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 520 37 4 :=
  .split 1 false packedTree51 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 520 37 4 :=
  .split 0 true packedTree50 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree70OK

private theorem numeric310Collision35S6Grouped4Support16Fast (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (251/80:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision35S6Grouped4Support16Fast (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision35S6Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,false,true]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision35S6Grouped4Support16Fast

#print axioms solution
