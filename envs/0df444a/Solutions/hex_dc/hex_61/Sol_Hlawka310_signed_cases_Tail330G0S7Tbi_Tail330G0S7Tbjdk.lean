-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S7Tbi_Tail330G0S7Tbjdk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:17:03.096273+00:00
-- url     : https://prove2.me/submissions/9ee2bec4-8d6d-4b0c-9610-33105aa0a652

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

private def gridExponents310SharedP100609D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229959330235, 10229959330238), (10461574731028, 10461574731031), (10694832765118, 10694832765121),
  (10929720303925, 10929720303928), (11166224516010, 11166224516013), (11404332856123, 11404332856126), (11644033054809, 11644033054812),
  (11885313108533, 11885313108536), (12128161270290, 12128161270293), (12372566040672, 12372566040675), (12618516159364, 12618516159367),
  (12866000597040, 12866000597043), (13115008547638, 13115008547641), (13365529420991, 13365529420994), (13617552835792, 13617552835795),
  (13871068612873, 13871068612876), (14126066768789, 14126066768792), (14382537509672, 14382537509675), (14640471225362, 14640471225365),
  (14899858483776, 14899858483779), (15160690025527, 15160690025530), (15422956758760, 15422956758763), (15686649754200, 15686649754203),
  (15951760240410, 15951760240413), (16218279599228, 16218279599231), (16486199361396, 16486199361399), (16755511202355, 16755511202358),
  (17026206938205, 17026206938208), (17298278521823, 17298278521826), (17571718039129, 17571718039132), (17846517705483, 17846517705486),
  (18122669862235, 18122669862238), (18400166973381, 18400166973384), (18679001622361, 18679001622364), (18959166508955, 18959166508958),
  (19240654446305, 19240654446308), (19523458358033, 19523458358036), (19807571275462, 19807571275465), (20092986334937, 20092986334940),
  (20379696775233, 20379696775236), (20667695935058, 20667695935061), (20956977250631, 20956977250634), (21247534253348, 21247534253351),
  (21539360567526, 21539360567529), (21832449908215, 21832449908218), (22126796079086, 22126796079089), (22422392970382, 22422392970385),
  (22719234556944, 22719234556947), (23017314896289, 23017314896292), (23316628126750, 23316628126753), (23617168465684, 23617168465687),
  (23918930207718, 23918930207721), (24221907723064, 24221907723067), (24526095455879, 24526095455882), (24831487922670, 24831487922673),
  (25138079710753, 25138079710756), (25445865476756, 25445865476759), (25754839945164, 25754839945167), (26064997906903, 26064997906906),
  (26376334217978, 26376334217981), (26688843798131, 26688843798134), (27002521629552, 27002521629555), (27317362755621, 27317362755624),
  (27633362279682, 27633362279685)
]

private def supportGrid310SharedP100609D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP100609D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP100609D32000N64 : supportGrid310SharedP100609D32000N64.Valid (100609/68609:ℚ) (100609/68609:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[1051051324130065885482572987502105971446415932371497033312163599316880322460893441043227553665703107172434393387277988716961510227049833125486082145422766021519940066097039595845384289222504229404752313516997725822611055969326053764164088662767238223900046997924631691646098583015866810483070110259790268643457040511735449337158397779776949325576961896093535319236110845660530228550303951282732348599986638929597289,
  583712896966245279949515738730485920227438235709197342667281508502472132350222559107271141228255065155103775716324658376505357529214894081041792311173429137807585255211633069368136150322169858441093734134274285265769611107100218484021157570369917885165354739077060106236212431022169869503931764210544718912373077633065872427352267395946443186980405399850423036241342654035838204528150819191726625353675083268462821,
  591515488851089480165703691934573047164451437609159517601059706625250437586980319284990403382323654546502026262384415092939543086949034207574493018598575943544714169004630243897017217677052882170538524118156491387828729133757197470967996429732953881230313134944337784068667440861000990404996016321464874089736898992214167012929011582618838124728375652623642320218098778189336653772142202134729255657215025336832335,
  922208637127670164812857788545527589407854249246313679406805299662750504900311377733565847505086731469647682877147708501913794357815659186824067852032139342644435056374926697231837521316180099349761433903956931719854314817934331861428690864469908318292299615492998111080008740656268716364254705567451694326300147703289549799703809217295611002340964460629184694639120491709076929206708029721129615402690874826769041,
  776106723662847077600095331335720069489598235893327274909149162113110121237194996978152196632853999268567081756768978721706799505190058482253918691032520052609911271090576555017013860556181127945908034333825765682514469045701375646484504496771176582112750883017731685010687348908063526955103749630405745665505520302300180894212129153963455167365271379026276660967126517711626661125878054135493129448237812753497502,
  613562815863291153189889206462221608228097051800107609443579387045013586517851976841409789409486486616107596192774285814023572353583567214562599734053097885539715089567934549612295254589175741852042906697378514569305907316771691740895957203189922286765061656947999933372573727292972848134805889980006386113689432573883579673411868695932308321654480819442027285315670453039892673604344882196381393430273493555933532,
  768397713422194010791841826977061893283669171120323908870875700540319758173879683717026166490241639249738342374527870025823153380489107203917724956579539232150941834457786279405368450899897956313919507425815045267320316906534531266992166018707172899730732749466655242124514583425841059815480868208677428709892561548601758728555952132153504015495251501102843236279505831306135861002920862579981037372449353722636622,
  1120888603534336851556412021238947937445832544608251052669896484523843123864098492316937467325680255352187141724962459984193718155908302473431940456264411636376926669894423498055655071900576165703484224122725223126657728549099071765193374103815294357485956156561296980103749748084976490558302794119309979510273843156983714257058138854973340066747072939440649191074118616674041796428609191902226219456695972760898435,
  985274148838053298604100898499978423784495518144584982656528794711289945666740677299497322846116620776876963945912396231042318956437492981456648945581928424120070671274606043052211577395152584322500874756004364516979883928107858119004595057613615518223755895144619155105166278095363524589721236426182384915216462325807728390322911915986075095509924811050416619837971595028922330389994938689705384289097150276277562,
  456327139898602502848809228462187528566186538721144095966212660209134421713398982494768018473261535627849750153718649035270280156639145092840389528815557853085716722351179783696933195525478542093425600582400509961887935797508841668243705897658693099500670200447193169854606700964441935248117777462340372972852945816024667502013230540233906692116812605014517508188401128308222307063444565566453820762496245194974327,
  824639763801744726878651378453130368783207638685705428227676281029206271233706233727806925980424922169532319156243916156606913722471702936925481503164495687440868414994708345892462809661300157888505075323325688015947341485941028130104456082231014708584509167173243134058012378565676168762877865493290116880827591471469843960679063094701844098553173617697145234536651147364361813541670462687344964849656968725321567,
  419201934828516374414386729661683096914421660254149519975331237048075124582379358110391795921119543983333233232879082310306330665840963943592408342404840691182843938264871454127575403286079065113449253621733358115540392689243235679128392443591621757277878514250794584978630799152010072302879906684796517645968183028792361363244165209253659343632418165022128480472885021935226181067757842665794903486800371922738699,
  4155454480785554592491897652460090424900647792163774]

private def model_packet0 : ClippedChartReplay 64 194 15 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8755114964043/10000000000000:ℚ),(31875509/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167098954799/10000000000000:ℚ),(1657783/3125000:ℚ),(698917/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7670124964043/10000000000000:ℚ),(187761/625000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(1316341/5000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(50728549/100000000:ℚ),(1316341/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5218056111729/10000000000000:ℚ),(45769729/100000000:ℚ),(45769729/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(436113/6250000:ℚ),(4944009/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028222032079/1250000000000:ℚ),(42462283/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7989003614043/10000000000000:ℚ),(21106323/50000000:ℚ),(11493301/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3334946104846974250136689682140146020749098980169910127897104223982231046041532351123432137966723973410980115120535037267635893350277933732183878512166663281130755211945080828342468109905428873753681687488316936439645714801918768614739894046937344 (-1594156342693492999896783/415028000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247495720686108114144630166920243966471333623323552108982841630024581009046016045795321214863219685474261249469537807686634061784592616923314336731257778808406879754895437586853818553358779080058447541927148051863857090625754088467022218133360896 (-19404421348349610916075827/5187850000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334017870353441429819842996857411921296276324575775372030061244846581987927039186135809258114834688421890602117447043072167788607172330736569794624150354864908172641339670136011315181158600041283365517726661668641549649111287815224980489011843331 (-19921407866171065828600827/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305459545945358342830252443700460038593604161604283152889806765981350073169506776065693852943609312661246124278564381015710685475843683304902644346609508867231086132510912484115490393540546417902373378540750395231962573237926147143705974592065665 (-3950153267683409646422211/1037570000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1220434674733214433335890849173895897741681944665971570354417039720924143066671595118456011208183170209811294412493519076241476691377400240732111448502360303162240989901110428874901459845856446464883476627589853837488819648744870179571608228622596 (-9945611875287184137404841/2593925000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2906740986577521670859987721702813901784082622184437907257627773426099002316284504377304568056796764787572198665007779139594266277266534060582364104825499271201529770115670054118889002682518129773122088983367842761928170901949577476506566144151808 (-19870291276481887948808733/5187850000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336016008600275143133360669313233588603463042926501969341780954702929782280720806734197330290178811612249106923155471888480181421108489702316108957182326288808509234043646223847155717920734549311997174204660000298971582270288414334545109268574469 (-19933347326301910169967921/5187850000000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3277434480363385707609934025896250822634842741350026177475608680543013729583128578418616058976040155559745056014479044473501325841162963910524191462630354522811312893244349553084826817321913397606763719375340138469583911901223095983654873554850054 (-39435252147560415588341397/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2513697037726723152704182019015595218684353377338610065039435244433800955675020402629685594093361309164122461072801461752304830308736088404379323754072307272728626997501630867632294405533054475014532232078397315775914839484831364333560617542733953 (-195901617663948073978831077/51878500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1747874616374011046705960855053993887295694295731474366992173231648641151456540922759216126250449914113574920614767781783694411640423367295589842344784966125579169019647122899620156046756734628960270396048037017073831615481717594212427591800996104 (-99398096621420133650475117/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1528950861405396010505674335984310147709066235842855403183017528087788833496173294892743912995598945654936087195323289283885874953624073600122804780914330884545857858791293674139326124990442800301355999935774834819869552752292671922598214397485321 (-12403523336267962531967901/3242406250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293399842764073406835822719103297858973377750961379715576047674452984785764416285196576083235501918741715689151632742070419901662664074026206498245725101482348824682267673558066565082374184318428464879200799684738001580059718965634249347071193349 (-98393536384611379995850839/25939250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876774148308218721446106497016779028380451039945332380298862369010510583463067908598085396248075188017817446988974429961008830383651191909426136450338776017825914981964244364108266005454226753030451321081032967420987093142126797334776467578196097 (-4855457426602784765184777/1296962500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2961886247345379906514989742042015725332427690309397206800008129759660828753929089692515770328461458852268021315199409640699715944738333586446882569290881949479876235334021325979585490654157148179484704371502437300518039470514344438019877174796417 (-197077500764294642046016641/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2723046696081635249756219628809536848580721339223856472377638191379404613397277281319519591610140121012981956391026931425236105365465446493474343195177797248736674388767176576974705901998837120204561958014230840401661731432930336133182186813534337 (-98418148435266653744699103/25939250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2485891547776271352809728499302143398921482719857114161841255851345949619643130954365623749155573260283627314491155416369834556033636966898826694535931032902260296057300545451755016678013637113167826716866895838690890665417911498667910765776589056 (-49546746277027678227205323/12969625000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3248387255053329822865867966263335505686119309508556826856086068750269974148183072081834763134048581721150416839002968661191830945270250342622947140689569463192900435532328934154479290505334510959906017021083220623317886562360973866462649346879744 (-197874238021178433975627747/51878500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2660059016838906318408448000535936077606161226805647174039330041297075304742644928391018841977074722432643868563250207148386981635102387364116962097306401019520656898457190506871695712661988941349263394516548830009835350510231070590748227848773762 (-49828182474778032866512449/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338694113340124334382776116747264255344694758897595502386990071925500918302959146230631630537044579766207771862634642143475244399683310484826486661916443707326290776302658350837301583363861555818699539889799306109963885166392036038713211068563726 (-198277677233454791988407679/51878500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3321275372913001591513864673924860351137648524267042957741386878525196032491995405810338223570635684604827395639880971862614230484623055814844375183105085588211745670810353776078072213551519475590969321259546622317600319555138698797278499602505984 (-39690538845739811210664483/10375700000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3309899271445744437211773887986026155870633487456573311894046605957155506881718963309515366025566910067005650880182450267278838308564759571143064491901741655221355666595735495911198084079530559606127868179272004290059608829596732475289438669082885 (-197772945674337994487513961/51878500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2949799533496255544229923198617745500451567342863646472452249101769268589367759534657442061454991867642585380160651751392563348124644976456238183502566448213200337384313916629376440418016107369611494386101010620350599967146259456565911053301612810 (-39659870937189563248740129/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1823702443002916725892983344579542783111569915223179648782844530549120730636804545120935055807374473810409623066484724143212536009832341529945201088667557889526519966786061155939046033991873113602502301374325325812569549291511870842944975771111693 (-99426109227139609182896361/25939250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3246396253665693088765001098457357794423604537060309381240884177649473742257408979372597066879791827887335468995968736738153895425308696976700914782476887198287519162281957420134326320733157628260403649000898036086404792417220834121723805033402629 (-96989259530468316490837227/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333662199505468995662009910053523318247653053147498166943074897034555024289073669958243180517717343828239841249021621810534271476994681276990347482411139506706889929982833127648491103225139498255308145534192656046190219198556596619077630468608261 (-3983856603252766221896367/1037570000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (10041/3200:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤194) (j : Fin n) :
    Fin 194 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough194 : ∀ j : Fin 2,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 2,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet0 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet0 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet0 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h194 : j.val<194
  · let offset : Fin 2 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough194 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 194 15 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3334946104846974250136689682140146020749098980169910127897104223982231046041532351123432137966723973410980115120535037267635893350277933732183878512166663281130755211945080828342468109905428873753681687488316936439645714801918768614739894046937344 (-1594156342693492999896783/415028000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247495720686108114144630166920243966471333623323552108982841630024581009046016045795321214863219685474261249469537807686634061784592616923314336731257778808406879754895437586853818553358779080058447541927148051863857090625754088467022218133360896 (-19404421348349610916075827/5187850000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 194 15 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3334017870353441429819842996857411921296276324575775372030061244846581987927039186135809258114834688421890602117447043072167788607172330736569794624150354864908172641339670136011315181158600041283365517726661668641549649111287815224980489011843331 (-19921407866171065828600827/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305459545945358342830252443700460038593604161604283152889806765981350073169506776065693852943609312661246124278564381015710685475843683304902644346609508867231086132510912484115490393540546417902373378540750395231962573237926147143705974592065665 (-3950153267683409646422211/1037570000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1220434674733214433335890849173895897741681944665971570354417039720924143066671595118456011208183170209811294412493519076241476691377400240732111448502360303162240989901110428874901459845856446464883476627589853837488819648744870179571608228622596 (-9945611875287184137404841/2593925000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2906740986577521670859987721702813901784082622184437907257627773426099002316284504377304568056796764787572198665007779139594266277266534060582364104825499271201529770115670054118889002682518129773122088983367842761928170901949577476506566144151808 (-19870291276481887948808733/5187850000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 194 15 4 :=
  .leaf (decodeClippedLeaf 16 3336016008600275143133360669313233588603463042926501969341780954702929782280720806734197330290178811612249106923155471888480181421108489702316108957182326288808509234043646223847155717920734549311997174204660000298971582270288414334545109268574469 (-19933347326301910169967921/5187850000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 194 15 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3277434480363385707609934025896250822634842741350026177475608680543013729583128578418616058976040155559745056014479044473501325841162963910524191462630354522811312893244349553084826817321913397606763719375340138469583911901223095983654873554850054 (-39435252147560415588341397/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2513697037726723152704182019015595218684353377338610065039435244433800955675020402629685594093361309164122461072801461752304830308736088404379323754072307272728626997501630867632294405533054475014532232078397315775914839484831364333560617542733953 (-195901617663948073978831077/51878500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1747874616374011046705960855053993887295694295731474366992173231648641151456540922759216126250449914113574920614767781783694411640423367295589842344784966125579169019647122899620156046756734628960270396048037017073831615481717594212427591800996104 (-99398096621420133650475117/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1528950861405396010505674335984310147709066235842855403183017528087788833496173294892743912995598945654936087195323289283885874953624073600122804780914330884545857858791293674139326124990442800301355999935774834819869552752292671922598214397485321 (-12403523336267962531967901/3242406250000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3293399842764073406835822719103297858973377750961379715576047674452984785764416285196576083235501918741715689151632742070419901662664074026206498245725101482348824682267673558066565082374184318428464879200799684738001580059718965634249347071193349 (-98393536384611379995850839/25939250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876774148308218721446106497016779028380451039945332380298862369010510583463067908598085396248075188017817446988974429961008830383651191909426136450338776017825914981964244364108266005454226753030451321081032967420987093142126797334776467578196097 (-4855457426602784765184777/1296962500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2961886247345379906514989742042015725332427690309397206800008129759660828753929089692515770328461458852268021315199409640699715944738333586446882569290881949479876235334021325979585490654157148179484704371502437300518039470514344438019877174796417 (-197077500764294642046016641/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2723046696081635249756219628809536848580721339223856472377638191379404613397277281319519591610140121012981956391026931425236105365465446493474343195177797248736674388767176576974705901998837120204561958014230840401661731432930336133182186813534337 (-98418148435266653744699103/25939250000000000000000000:ℚ) true))))

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 194 15 4 :=
  .split 2 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 194 15 4 :=
  .split 0 true packedTree2_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 194 15 4 :=
  .leaf (decodeClippedLeaf 16 2485891547776271352809728499302143398921482719857114161841255851345949619643130954365623749155573260283627314491155416369834556033636966898826694535931032902260296057300545451755016678013637113167826716866895838690890665417911498667910765776589056 (-49546746277027678227205323/12969625000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 194 15 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3248387255053329822865867966263335505686119309508556826856086068750269974148183072081834763134048581721150416839002968661191830945270250342622947140689569463192900435532328934154479290505334510959906017021083220623317886562360973866462649346879744 (-197874238021178433975627747/51878500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2660059016838906318408448000535936077606161226805647174039330041297075304742644928391018841977074722432643868563250207148386981635102387364116962097306401019520656898457190506871695712661988941349263394516548830009835350510231070590748227848773762 (-49828182474778032866512449/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338694113340124334382776116747264255344694758897595502386990071925500918302959146230631630537044579766207771862634642143475244399683310484826486661916443707326290776302658350837301583363861555818699539889799306109963885166392036038713211068563726 (-198277677233454791988407679/51878500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3321275372913001591513864673924860351137648524267042957741386878525196032491995405810338223570635684604827395639880971862614230484623055814844375183105085588211745670810353776078072213551519475590969321259546622317600319555138698797278499602505984 (-39690538845739811210664483/10375700000000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3309899271445744437211773887986026155870633487456573311894046605957155506881718963309515366025566910067005650880182450267278838308564759571143064491901741655221355666595735495911198084079530559606127868179272004290059608829596732475289438669082885 (-197772945674337994487513961/51878500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2949799533496255544229923198617745500451567342863646472452249101769268589367759534657442061454991867642585380160651751392563348124644976456238183502566448213200337384313916629376440418016107369611494386101010620350599967146259456565911053301612810 (-39659870937189563248740129/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1823702443002916725892983344579542783111569915223179648782844530549120730636804545120935055807374473810409623066484724143212536009832341529945201088667557889526519966786061155939046033991873113602502301374325325812569549291511870842944975771111693 (-99426109227139609182896361/25939250000000000000000000:ℚ) true)))

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3246396253665693088765001098457357794423604537060309381240884177649473742257408979372597066879791827887335468995968736738153895425308696976700914782476887198287519162281957420134326320733157628260403649000898036086404792417220834121723805033402629 (-96989259530468316490837227/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333662199505468995662009910053523318247653053147498166943074897034555024289073669958243180517717343828239841249021621810534271476994681276990347482411139506706889929982833127648491103225139498255308145534192656046190219198556596619077630468608261 (-3983856603252766221896367/1037570000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 194 15 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 194 15 4 :=
  .split 0 true packedTree11_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 194 15 4 :=
  .split 1 true packedTree8_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree16OK_packet0

private theorem numeric310Signed330TailsG0S7CompactSplitPartTbiGrouped4Support16 (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(10041/3200 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (10041/3200:ℚ) (100609/32000:ℚ) (100609/68609:ℚ) supportGrid310SharedP100609D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100609D32000N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0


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

private def supportWords_packet1 : Array ℕ := #[876163278865051543851898566128303061439444497104547478886982697881610922919733969720401593555873678145912333568216674587909631061565021194192959162864767158047877883197906026405387099309460412673692067074997948627208476158783128296279087435564591140409869672583867295724875758389917469820996394740971895678541529358341614214720024434792154419454441615973677271913417190338988225435313813358675115429805937253086725,
  547362850980981156725936439015859432585251093840223357274894893077784996571544691052145333847716689901417042593391249204213643114486583377015081291902428343028144220060417579793259939331407479912067761115967691058439692759397885891631463647288001772743467985095975152447541803344024304733299597149747104573759169235681325968970056809304836177508700924406336103458579528715695335878422213714344391022625086439624480,
  603768399245361482217863804685567516277193041262725362085032932829923294772432140412052317886050525419603982584386937220526680438340642276427042810756686986587201012518990168054095993625703173511814576608609529383232648464111280932626005353188737976854359620397975950080405652164122326015201466775653336621043335631259083202177132478380804471205430193817805540087560689026955902251349922067917329357605105473991959,
  569457693660373511678469344006024148620471373953496193542939345437788247734910887099163611696355745868083524516652786100078653576622579750667489376047687764692474573096755891085562708118396903627851802795074168189694117280444947119943432620259275021573334086025832330333667055480058115598782219244115794905958684480600114571518957490051594953107458032289974380429973229058136596253257775539721694645679148681291475,
  791209495201404533332707524740062365730940087815542129353225933995214790634054913905991923271804224577487219108887798661312755952585586307720780274916678171051788474734939702300047369910579417005944005917059785090975008404824994214222520147408787290381242267480778413273100936025019404449099372400185924878485571247649763179145461834232693282320663958069481332168133124517338043353179642426515558357118164895363275,
  1103421645440376972077426814637737621627482865774426071491473119227441287422758125310731050838616868257200059051786134340677949770732499891755938749050959869846844521716250746017516793356132577234495753341837410547741214815090472224639081903924414831236536127263082046039500908774408353300360166490539575590640849066399894614526341965977605749641689777266695450951138670750819864835304013305473554701836353767910279,
  723449703649744395797789364658436170614634445784324484456795751452994219665876774092792028141957144996491928033681348226519610389271635188381553250336140565719280610203450625266868018368647784102112526060890019905504486812790795489949568265333065500812177534042731934892513383910367480547250734425001600416331628406006593706842533275083033956076193714048242173006431315412407561115519675383854340072982692668939565,
  722835254053656710828961443603097017319081362945524165643297295836392914428282015656966995441212799891600716719086145566244779628280987794253172523692822634173916574168945792289817878197676582968933904728252430755925754199157306115084104546685205863633772760667975736978976903656919947726337590753987608899774565934591130415892468474221406135989636823290751523684221830602113267733589420475339107414419443537142655,
  460509049086263829794433028698248938008834021954480027083116269798617643407919463372370412126541355968664436695533375076965336448361675026789859634458110706118433187853522538045912800774567209389159382525268379933486458981196851415817255566680051099881618163010954557772023488080387641825947901368921331928541535175050473367719327942883698567203630727172098645023898842974295097189643621379221650197322004493137651,
  783568318520110619432865638869177795580724203159688626630882897607659328842747238894233945305697828721332750608816076729464614257831206948727113179263476475234372520964157541344610053403665293386696787003102045006289370154047584351885743201593011715600649603372335443076219119603116339577326758913985370612774656397126652748449393873794356254462155627955916655460482816885073846433225384880405233303514680146126156,
  427476085405670220364227559202204112134184267383991568613422271427471596491333379468612785167673797249247442377554064592570502102787697534473288801582654230137174533525848442334873689434296335001439089537305252363492444887522565672309845832215922231814882664627741885859165099392626553220194512061459400119965299506257532727529031000783905432554960394232724365453060209684861148260055490474978754820551486357417407,
  834008897294154733759850652502806175148616705254988044592872061529488244504662361502648508109661406669082740405844037346423460995462521608189806962973057928211332617130748819430379605736871699876420442947178274293380054642691540876652844336744392336469882739214955768054387036875801059645648899706812534569508145830529376865407787958634563709820848853881074910509822817763907950489266936092429050517795477260897730,
  11890693307899133145586787449572898200138391869706647756893591028807986921845730857969154969127366972029015226646422338156293212435899268710988765416043290957621867689635276896566486123516421561446246925856347328711531922346487641472326184383483062965372493089891972216571411824468395275344421235060948912777233]

private def model_packet1 : ClippedChartReplay 64 204 16 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7670124964043/10000000000000:ℚ),(187761/625000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028222032079/1250000000000:ℚ),(42462283/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(1316341/5000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516975917791/10000000000000:ℚ),(79133/250000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973345054799/10000000000000:ℚ),(13193023/25000000:ℚ),(494093/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(50728549/100000000:ℚ),(1316341/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5218056111729/10000000000000:ℚ),(45769729/100000000:ℚ),(45769729/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(875511496333/1000000000000:ℚ),(31875509/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167098942791/10000000000000:ℚ),(1657783/3125000:ℚ),(325203/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7989003614043/10000000000000:ℚ),(21106323/50000000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 204 16 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3319651633257801583688561568988502263023822510714722286036245337329695497927440643050713324720509423837365966191424008941572619901909874435954480784214976000780690836704450390355106006040148983948576818200570913973960096346771441876061722995245312 (-49588917786549825456000219/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935030491956229379504340346765190191030865444907573364158229557554753922608876785609969552639222809603481958711650812570580027565013044086751463393862131312257331273102421584414755219760834445678244555577796711954508227408900571501132552171606145 (-39378968380812356589526671/10375700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3323799190328915472600722236067968423450326716588343701133941217872645932438499554394171962033807095698043833134391116688216183576137601624386434051050440554421844302326820799451245160110326684985771771691650347834585627368838742147818664531411073 (-39720699046035124144185759/10375700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2298203898043030312308317537697476895361840965536675938151896378439133151740609945312255992584789977324461039727398605871895138206129157036808963450884209041275671205990010522323466749969033138627668421279022401192725463383660601937392915373043968 (-1978659100151428073931/518785000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112181402585881918395323365535732104983401339039795533446517191148647353913003646843734597611426439745577836156623410872836384433309533621328411217982506421076696695817169818980977471331784819389598343740338631602414061440596385090732208932356225 (-49079728534385496103266231/12969625000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2126409955602255653940569892978997929079841352633694126609621485141807966625976272236744413919172816601807920087496664673781998677510572964869125553876522707390413170931097305451237510141416985925849453649456473031472823592603688330373046090510599 (-99038745428843519922572823/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1367106924891977627836536208678786873347717337871947141589578649222915935194882396628778964220423051372110774704820496863858385296194590949245356230594026740018111376163201926702443709731708860755087691019410248836450619386180425415598407230329096 (-198064853082001732218818937/51878500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3298672132379039501945686576676550779091088208286692795129631275506729326491967361537328343456947409277153776646577921992091845886782089347613333854228527107524064003991268361701365222768565031702778740206544528710475952966371337942576813755531527 (-39420421004052116974482321/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1688722868715384552495199288475695441581484299262785880465021796356766123535937782911623266279476409440283209319322793489077500757301254641375565162363088452917429500827112064762602338751386129837450550872102677599217227818058315913422534330970375 (-99055112530841451951016527/25939250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527200261845001420214928423202186814583206939290335142773557618569381200274000572973346962372928893069962320719159811110685173646607945130758092681600173593714047958003475537346427938117774678865901819974654498692778280555289202700379484703830280 (-198141765438746290662330183/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977916306975442413098613179719631916348327755268010939826080244373961817752157306442755664653202889332314024432853440606824310398831326820905291360386857002185676791930296638171418690281281510512256437186998487711012164962575244567378326783643912 (-49492679852898638894853147/12969625000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2059087676274184098276138697767970966141051485476242210916646312017025569793024660238333768268494668890763808064239790161514322016355770187300124002343695096633215929415867022116217841911268967444709696663207105836087827936878631894900277450055936 (-49632303777121284290427231/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1416538895449700561085870404689821200378094438902775994427588405150213178406806127256160497420579124875146164668569985159880587428245194334199419422344365937905994078824528951179907298194173594342321948266332274831512472930564282100152260467290368 (-39680412975021301874307321/10375700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2464179372764765355065651818342267349549276970718693129173347917918121046479109039314411510189733241560583106855037958024896908081772615221639877324414062827656098237222096544018069685872779418811773490814109786737155017537865947123296492988399872 (-49417735427541340636579929/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1354536675808744266819415018148510330574129717503946150705306457928508109974657801953819457433679930539573797630166658440679347939141882871940095654707611259792452369872234298967288108327683721988579586694806673386329335297026141029918592030384384 (-317032144484663668414473/83005600000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1088986647589696936232178109754687583170137707660547010091199713670701991708176313503151480895754639410961174184839267944568088084041846181967310622895529456615224481596800744497729522230942477086155611801785951951877382205273817992343228864393346 (-49422788037022341425921913/12969625000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527355631790673462382729628064478860760993627905421498124656312307918565545987813527681939046728796248408907513803657356731423643851131039881121259453412806740893329359697202393166149982464975003500566682931688058981806431161751646390463080128768 (-198740786184878237308913703/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313706808526475012930998760405797812410363125693185185925303895503123852482108007933137454968240615636485975239451700803742076321122818820227841339672561922172464150296998938007593597808355085553157475098194486721245628636813651275017200169672960 (-198594289135318348960882029/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 956373931909592228496908941743127755271724221035743020261704385218746555838218546375897980348968657672988978369876956314475574938467074978636787147707895617354509349373371598356552111299285878694164742221431516974734252397243587003869561345503361 (-198495850223715705398541123/51878500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1155385511106539325996079198599593189741825331626282388162234537972257092006773417176695806192176505364145414137276216261958674134149613614909002086806190509576761413959683426447659415722538857581412292911506965263236946691458340747359828885397767 (-99670999745573394427377507/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290315101332755893044433042151459261566966486304500360876000012005188928030569346788456665799039802287234973726728025753980754116724046198751024356575509505715654357452891395964109625960550725532772486344784257323225339351182684362772545954386183 (-198051369672812040612979647/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 841565544079355498169935664263762437094546335555756491132082363932700253922591440742372856181822359628043055743087924122656931039873271246740794589426033057619820126695583630918295881624906223786629588167180099098121810902074077930033424341041416 (-198111902565368654060053263/51878500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1216775732047828737461722548375018383901022728286924652974322223248122375503319554665355510840621498147203063058596716648792921027183880905775016679141038532993005312402965778867717330132468575086387528491105304111791553357084629857099554612252935 (-199283589620379828983146191/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1079598109315133278347034812993630297074073244790024413277523570561113523595633719439613608660344953445222896329040613441676022409656962805076723852574684157027765679680116057706034988569512399874123803538335665942380207177695404602064641991905543 (-198333786391435970969022327/51878500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 985754792363674788489064595907320026331757774894876155721480867905142531274825617217211856829902399831633539181255280237454275587253093017130942406985687490087657538830368668241052106192724064042666376016348812402806965892220630135170343371002120 (-198631449273949802864192541/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 590442364165265560938806239012726295866549241511606669120869879098178473104191862399830629478983073969493745407051461446216361186404303328166268196665890711041061341566751887138920904343037251775193262173824108410316066088288171399730213265969416 (-196936616889771155228362947/51878500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2813789125852490855099644617212861361068425518001609967254113013785193240492373411740719842555563193400297897972923518863789229704469977819490925908426599221773525973989864615368069576241921318440887831350540302012078696172193862388298417637531908 (-3974167653178855371627/1037570000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303390820514488730988301119811291668922820711123782385492780029494511722354848585824558024422680910216883117419326238110934095657145949783836831251674386378273829498417133798112634635183971294097024452775485580682360423451090910691429840735924353 (-39476811395576671421985009/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2866861155070349982693863708186510102229710385301524602680135931837079934399954443179109214368355109508566791728232759373867343689752603421972853616447395308819667665560676050009180519026464615688918121204311131536448745006714846431448880813125892 (-198862477482725038966142079/51878500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2569141760064639269255596568342482493114468976312441802666750440857662053752049532998403687853320023506680742833967293207768998040137130333722379324910613082878298751289258791275066677818462736029081213712101322378633296361520834543924102556995854 (-39338968866499435460084079/10375700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2409802470425640020676003629589469078840799531037168464199039562327207097877502445523079073517881591291311342847994171367819154767565056677761531771461628576088997055550258458276392711799246426955530601954333414046803363446425582882600181192048903 (-3956961111650721061809/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394852625785534889327084787714577484362752418416330131446701802949437766581342934785055168588925723956354070597490221005016085763707991298475672411300712180176636220462400466742512734395935690414653601567596061857680684457050584708806201122083080 (-198458321803764983621477559/51878500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1988729392671573698302171457936152394521926455316265447672478789199115671267949550775529049304158371314578432508002753809332717626280452982193541271276907016914408837261992398166294525570347973798651775500719422298965269616792144334990278217335040 (-39812333306161215860837463/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371952904381072720559920414354207883495722096421018995343303864109328576353000968681936505538737694138059663065115120378714424155162949078788309931324662266162135921453981984240268892702005435881993591164292067110003027924945531976646297199992962 (-24367475114714948323587081/6484812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1525260349839179321007760262126732961880987101487866891419812051785825191299360764852998354666749632864774733185868568218118392622885446622481103361545258185918689600821383335028139579585042917170946479288874012107127628462580336404862092675150094 (-197490365055149601667112583/51878500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2620813245782280121885115119254201646114243629122060118038053485812716386755577281261161014245006085652057361906871228868706019906995008627991709685542923144220128821270342982789485290268861091903914798602194962244787988801489361639216199691661568 (-197709065041400517829429299/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1762725691050329165430957158579491687544767016331617676786001363168876595285929128794421627690577568943165039141833048006092276807143766151284751818167455460309020950537187096075143018771176093701916010949090246375898411113438899997017992418963712 (-49544668332466745118628983/12969625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1476170818288288066190496877682602049328485319005691190188870350604355182041468640653011284312929262133385786124832142617283513610463242649839070442615174663399361956729993641073256312428271197645981608480545363723556356955314209238087456523993217 (-99086454669385609624617171/25939250000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1418447041548621968046163431771901654580614370700589046956825782613294188197828008229924532081615589939884224158064985951314584397583881760922743158476526003584634961264200094355258765007222259131343893956635846105937360950037822939425616359170311 (-199218794325747857561765091/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097955335377371102929182930898271899452745228328852499824248058816005124436439165907347904156863567967923158146992328891564529754842801090820739170493790067051711120230561762110809635556303803523426678369283104057309567437059065720475544775098632 (-99515452853775084490061529/25939250000000000000000000:ℚ) true))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (10041/3200:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤204) (j : Fin n) :
    Fin 204 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough204 : ∀ j : Fin 12,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 12,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet1 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet1 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet1 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h204 : j.val<204
  · let offset : Fin 12 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough204 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3319651633257801583688561568988502263023822510714722286036245337329695497927440643050713324720509423837365966191424008941572619901909874435954480784214976000780690836704450390355106006040148983948576818200570913973960096346771441876061722995245312 (-49588917786549825456000219/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935030491956229379504340346765190191030865444907573364158229557554753922608876785609969552639222809603481958711650812570580027565013044086751463393862131312257331273102421584414755219760834445678244555577796711954508227408900571501132552171606145 (-39378968380812356589526671/10375700000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 204 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3323799190328915472600722236067968423450326716588343701133941217872645932438499554394171962033807095698043833134391116688216183576137601624386434051050440554421844302326820799451245160110326684985771771691650347834585627368838742147818664531411073 (-39720699046035124144185759/10375700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2298203898043030312308317537697476895361840965536675938151896378439133151740609945312255992584789977324461039727398605871895138206129157036808963450884209041275671205990010522323466749969033138627668421279022401192725463383660601937392915373043968 (-1978659100151428073931/518785000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112181402585881918395323365535732104983401339039795533446517191148647353913003646843734597611426439745577836156623410872836384433309533621328411217982506421076696695817169818980977471331784819389598343740338631602414061440596385090732208932356225 (-49079728534385496103266231/12969625000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 204 16 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2126409955602255653940569892978997929079841352633694126609621485141807966625976272236744413919172816601807920087496664673781998677510572964869125553876522707390413170931097305451237510141416985925849453649456473031472823592603688330373046090510599 (-99038745428843519922572823/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1367106924891977627836536208678786873347717337871947141589578649222915935194882396628778964220423051372110774704820496863858385296194590949245356230594026740018111376163201926702443709731708860755087691019410248836450619386180425415598407230329096 (-198064853082001732218818937/51878500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3298672132379039501945686576676550779091088208286692795129631275506729326491967361537328343456947409277153776646577921992091845886782089347613333854228527107524064003991268361701365222768565031702778740206544528710475952966371337942576813755531527 (-39420421004052116974482321/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1688722868715384552495199288475695441581484299262785880465021796356766123535937782911623266279476409440283209319322793489077500757301254641375565162363088452917429500827112064762602338751386129837450550872102677599217227818058315913422534330970375 (-99055112530841451951016527/25939250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527200261845001420214928423202186814583206939290335142773557618569381200274000572973346962372928893069962320719159811110685173646607945130758092681600173593714047958003475537346427938117774678865901819974654498692778280555289202700379484703830280 (-198141765438746290662330183/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977916306975442413098613179719631916348327755268010939826080244373961817752157306442755664653202889332314024432853440606824310398831326820905291360386857002185676791930296638171418690281281510512256437186998487711012164962575244567378326783643912 (-49492679852898638894853147/12969625000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 204 16 4 :=
  .split 2 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 false packedTree2_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 204 16 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2059087676274184098276138697767970966141051485476242210916646312017025569793024660238333768268494668890763808064239790161514322016355770187300124002343695096633215929415867022116217841911268967444709696663207105836087827936878631894900277450055936 (-49632303777121284290427231/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1416538895449700561085870404689821200378094438902775994427588405150213178406806127256160497420579124875146164668569985159880587428245194334199419422344365937905994078824528951179907298194173594342321948266332274831512472930564282100152260467290368 (-39680412975021301874307321/10375700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2464179372764765355065651818342267349549276970718693129173347917918121046479109039314411510189733241560583106855037958024896908081772615221639877324414062827656098237222096544018069685872779418811773490814109786737155017537865947123296492988399872 (-49417735427541340636579929/12969625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1354536675808744266819415018148510330574129717503946150705306457928508109974657801953819457433679930539573797630166658440679347939141882871940095654707611259792452369872234298967288108327683721988579586694806673386329335297026141029918592030384384 (-317032144484663668414473/83005600000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 204 16 4 :=
  .leaf (decodeClippedLeaf 16 1088986647589696936232178109754687583170137707660547010091199713670701991708176313503151480895754639410961174184839267944568088084041846181967310622895529456615224481596800744497729522230942477086155611801785951951877382205273817992343228864393346 (-49422788037022341425921913/12969625000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2527355631790673462382729628064478860760993627905421498124656312307918565545987813527681939046728796248408907513803657356731423643851131039881121259453412806740893329359697202393166149982464975003500566682931688058981806431161751646390463080128768 (-198740786184878237308913703/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1313706808526475012930998760405797812410363125693185185925303895503123852482108007933137454968240615636485975239451700803742076321122818820227841339672561922172464150296998938007593597808355085553157475098194486721245628636813651275017200169672960 (-198594289135318348960882029/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 956373931909592228496908941743127755271724221035743020261704385218746555838218546375897980348968657672988978369876956314475574938467074978636787147707895617354509349373371598356552111299285878694164742221431516974734252397243587003869561345503361 (-198495850223715705398541123/51878500000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 204 16 4 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1155385511106539325996079198599593189741825331626282388162234537972257092006773417176695806192176505364145414137276216261958674134149613614909002086806190509576761413959683426447659415722538857581412292911506965263236946691458340747359828885397767 (-99670999745573394427377507/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290315101332755893044433042151459261566966486304500360876000012005188928030569346788456665799039802287234973726728025753980754116724046198751024356575509505715654357452891395964109625960550725532772486344784257323225339351182684362772545954386183 (-198051369672812040612979647/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 841565544079355498169935664263762437094546335555756491132082363932700253922591440742372856181822359628043055743087924122656931039873271246740794589426033057619820126695583630918295881624906223786629588167180099098121810902074077930033424341041416 (-198111902565368654060053263/51878500000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1216775732047828737461722548375018383901022728286924652974322223248122375503319554665355510840621498147203063058596716648792921027183880905775016679141038532993005312402965778867717330132468575086387528491105304111791553357084629857099554612252935 (-199283589620379828983146191/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1079598109315133278347034812993630297074073244790024413277523570561113523595633719439613608660344953445222896329040613441676022409656962805076723852574684157027765679680116057706034988569512399874123803538335665942380207177695404602064641991905543 (-198333786391435970969022327/51878500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 985754792363674788489064595907320026331757774894876155721480867905142531274825617217211856829902399831633539181255280237454275587253093017130942406985687490087657538830368668241052106192724064042666376016348812402806965892220630135170343371002120 (-198631449273949802864192541/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 590442364165265560938806239012726295866549241511606669120869879098178473104191862399830629478983073969493745407051461446216361186404303328166268196665890711041061341566751887138920904343037251775193262173824108410316066088288171399730213265969416 (-196936616889771155228362947/51878500000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 204 16 4 :=
  .split 2 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 204 16 4 :=
  .split 0 false packedTree11_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 204 16 4 :=
  .split 1 false packedTree6_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree15OK_packet1⟩

private def packedTree17 : ClippedChartTree 204 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2813789125852490855099644617212861361068425518001609967254113013785193240492373411740719842555563193400297897972923518863789229704469977819490925908426599221773525973989864615368069576241921318440887831350540302012078696172193862388298417637531908 (-3974167653178855371627/1037570000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303390820514488730988301119811291668922820711123782385492780029494511722354848585824558024422680910216883117419326238110934095657145949783836831251674386378273829498417133798112634635183971294097024452775485580682360423451090910691429840735924353 (-39476811395576671421985009/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2866861155070349982693863708186510102229710385301524602680135931837079934399954443179109214368355109508566791728232759373867343689752603421972853616447395308819667665560676050009180519026464615688918121204311131536448745006714846431448880813125892 (-198862477482725038966142079/51878500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 204 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2569141760064639269255596568342482493114468976312441802666750440857662053752049532998403687853320023506680742833967293207768998040137130333722379324910613082878298751289258791275066677818462736029081213712101322378633296361520834543924102556995854 (-39338968866499435460084079/10375700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2409802470425640020676003629589469078840799531037168464199039562327207097877502445523079073517881591291311342847994171367819154767565056677761531771461628576088997055550258458276392711799246426955530601954333414046803363446425582882600181192048903 (-3956961111650721061809/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394852625785534889327084787714577484362752418416330131446701802949437766581342934785055168588925723956354070597490221005016085763707991298475672411300712180176636220462400466742512734395935690414653601567596061857680684457050584708806201122083080 (-198458321803764983621477559/51878500000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 204 16 4 :=
  .split 0 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 204 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1988729392671573698302171457936152394521926455316265447672478789199115671267949550775529049304158371314578432508002753809332717626280452982193541271276907016914408837261992398166294525570347973798651775500719422298965269616792144334990278217335040 (-39812333306161215860837463/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371952904381072720559920414354207883495722096421018995343303864109328576353000968681936505538737694138059663065115120378714424155162949078788309931324662266162135921453981984240268892702005435881993591164292067110003027924945531976646297199992962 (-24367475114714948323587081/6484812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1525260349839179321007760262126732961880987101487866891419812051785825191299360764852998354666749632864774733185868568218118392622885446622481103361545258185918689600821383335028139579585042917170946479288874012107127628462580336404862092675150094 (-197490365055149601667112583/51878500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2620813245782280121885115119254201646114243629122060118038053485812716386755577281261161014245006085652057361906871228868706019906995008627991709685542923144220128821270342982789485290268861091903914798602194962244787988801489361639216199691661568 (-197709065041400517829429299/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1762725691050329165430957158579491687544767016331617676786001363168876595285929128794421627690577568943165039141833048006092276807143766151284751818167455460309020950537187096075143018771176093701916010949090246375898411113438899997017992418963712 (-49544668332466745118628983/12969625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1476170818288288066190496877682602049328485319005691190188870350604355182041468640653011284312929262133385786124832142617283513610463242649839070442615174663399361956729993641073256312428271197645981608480545363723556356955314209238087456523993217 (-99086454669385609624617171/25939250000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 204 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1418447041548621968046163431771901654580614370700589046956825782613294188197828008229924532081615589939884224158064985951314584397583881760922743158476526003584634961264200094355258765007222259131343893956635846105937360950037822939425616359170311 (-199218794325747857561765091/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097955335377371102929182930898271899452745228328852499824248058816005124436439165907347904156863567967923158146992328891564529754842801090820739170493790067051711120230561762110809635556303803523426678369283104057309567437059065720475544775098632 (-99515452853775084490061529/25939250000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 204 16 4 :=
  .split 0 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 204 16 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 204 16 4 :=
  .split 1 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 204 16 4 :=
  .split 1 true packedTree16_packet1 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree25OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show tree_packet1=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S7CompactSplitPartTbjdkGrouped4Support16 (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(10041/3200 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (10041/3200:ℚ) (100609/32000:ℚ) (100609/68609:ℚ) supportGrid310SharedP100609D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100609D32000N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S7CompactSplitPartTbiGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S7CompactSplitPartTbjdkGrouped4Support16⟩

#print axioms solution
