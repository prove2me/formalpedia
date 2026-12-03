-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S8Tbjc_Tail330G0S8Tbjdl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:37:11.473257+00:00
-- url     : https://prove2.me/submissions/bbbfecfd-8704-485b-8cff-00290233302b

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

private def gridExponents310SharedP12601D4000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114665625749, 10114665625752), (10229745385610, 10229745385613), (10345237572372, 10345237572375),
  (10461140498868, 10461140498871), (10577452497581, 10577452497584), (10694171920277, 10694171920280), (10811297137633, 10811297137636),
  (10928826538883, 10928826538886), (11046758531475, 11046758531478), (11165091540729, 11165091540732), (11283824009510, 11283824009513),
  (11402954397907, 11402954397910), (11522481182922, 11522481182925), (11642402858162, 11642402858165), (11762717933547, 11762717933550),
  (11883424935017, 11883424935020), (12004522404250, 12004522404253), (12126008898385, 12126008898388), (12247882989757, 12247882989760),
  (12370143265632, 12370143265635), (12492788327951, 12492788327954), (12615816793079, 12615816793082), (12739227291563, 12739227291566),
  (12863018467892, 12863018467895), (12987188980266, 12987188980269), (13111737500365, 13111737500368), (13236662713130, 13236662713133),
  (13361963316545, 13361963316548), (13487638021423, 13487638021426), (13613685551201, 13613685551204), (13740104641737, 13740104641740),
  (13866894041108, 13866894041111), (13994052509421, 13994052509424), (14121578818621, 14121578818624), (14249471752306, 14249471752309),
  (14377730105543, 14377730105546), (14506352684696, 14506352684699), (14635338307246, 14635338307249), (14764685801626, 14764685801629),
  (14894394007050, 14894394007053), (15024461773354, 15024461773357), (15154887960836, 15154887960839), (15285671440096, 15285671440099),
  (15416811091888, 15416811091891), (15548305806967, 15548305806970), (15680154485943, 15680154485946), (15812356039138, 15812356039141),
  (15944909386444, 15944909386447), (16077813457186, 16077813457189), (16211067189985, 16211067189988), (16344669532628, 16344669532631),
  (16478619441937, 16478619441940), (16612915883639, 16612915883642), (16747557832247, 16747557832250), (16882544270930, 16882544270933),
  (17017874191399, 17017874191402), (17153546593787, 17153546593790), (17289560486533, 17289560486536), (17425914886268, 17425914886271),
  (17562608817708, 17562608817711), (17699641313537, 17699641313540), (17837011414310, 17837011414313), (17974718168339, 17974718168342),
  (18112760631594, 18112760631597), (18251137867602, 18251137867605), (18389848947347, 18389848947350), (18528892949172, 18528892949175),
  (18668268958684, 18668268958687), (18807976068659, 18807976068662), (18948013378949, 18948013378952), (19088379996395, 19088379996398),
  (19229075034734, 19229075034737), (19370097614512, 19370097614515), (19511446863000, 19511446863003), (19653121914108, 19653121914111),
  (19795121908303, 19795121908306), (19937445992524, 19937445992527), (20080093320109, 20080093320112), (20223063050709, 20223063050712),
  (20366354350212, 20366354350215), (20509966390673, 20509966390676), (20653898350230, 20653898350233), (20798149413036, 20798149413039),
  (20942718769188, 20942718769191), (21087605614650, 21087605614653), (21232809151189, 21232809151192), (21378328586302, 21378328586305),
  (21524163133151, 21524163133154), (21670312010496, 21670312010499), (21816774442627, 21816774442630), (21963549659305, 21963549659308),
  (22110636895692, 22110636895695), (22258035392293, 22258035392296), (22405744394895, 22405744394898), (22553763154503, 22553763154506),
  (22702090927285, 22702090927288), (22850726974511, 22850726974514), (22999670562493, 22999670562496), (23148920962536, 23148920962539),
  (23298477450873, 23298477450876), (23448339308618, 23448339308621), (23598505821706, 23598505821709), (23748976280844, 23748976280847),
  (23899749981455, 23899749981458), (24050826223630, 24050826223633), (24202204312075, 24202204312078), (24353883556061, 24353883556064),
  (24505863269375, 24505863269378), (24658142770273, 24658142770276), (24810721381429, 24810721381432), (24963598429890, 24963598429893),
  (25116773247029, 25116773247032), (25270245168501, 25270245168504), (25424013534195, 25424013534198), (25578077688191, 25578077688194),
  (25732436978715, 25732436978718), (25887090758101, 25887090758104), (26042038382740, 26042038382743), (26197279213046, 26197279213049),
  (26352812613409, 26352812613412), (26508637952158, 26508637952161), (26664754601520, 26664754601523), (26821161937578, 26821161937581),
  (26977859340237, 26977859340240), (27134846193180, 27134846193183), (27292121883833, 27292121883836), (27449685803328, 27449685803331),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP12601D4000N128[i.val]!⟩

private theorem supportGridValid310SharedP12601D4000N128 : supportGrid310SharedP12601D4000N128.Valid (12601/8601:ℚ) (12601/8601:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[542594329488204920602551637890776048017982799779666251233306188212435196321036471026868611673537067838752989560742580683482038865698083299679711300723272724878214180114264373171390505598360687085141100988514021288388428959490409517267915805713644115679558467085926156484606831135499303529317176634954761224244370330003247756635700284699375855858020514536940344597824112019588210283832730644939229367729281141687726,
  650110708897941653125779092363020467174519544751390556135795846433623321449508308812973421813799460048149137545816509588935250462457563852933994440064367724015436195313990992186767991064561512119064209169540649480364406149928387302172449001563855972028898042414508443485585606212604275777215164293495285005608955754715762630321581170460868455921627036362138234588898720475686659055618621446049159281866400939880215,
  538477144445815600712133319932485482420915378529170642452960140016396417307780543714635142326465652867115054037839757258596071907861001508378319433989019042924309336546825937224287011510956328536156007494516697989518465144121019860380633510248008779656964398974995927690366572432345604752363717379138935581321794616437891810896315382782972703507358400697983024802320306049574950228480053137481427254881602020492778,
  628225055404048799304402313515504645502123027255338599652922463760987340295866312064796647909057696174756265044616792333798212779487746868596261358589772824437945971204012508025653675500783350799146253348216050068139852260532211776767135853341661374932861696424894853596279729748201685611936809674416545387448174109176238982505374882968398582083784061132165455485058121803987988783185094794892033224215596258358391,
  563914142807559028236819962091318778297396563408964392289976208383367308167819652985970865351200120828476623045260687499322708065627577340188343599155543012343557237138617384132394933562151505435676888697125513024922906623906402407946701419786025627366950847253409873951880647898968708016490306166005723372119639165877418098683984665372643551212435820550162547807149113868376720965257858854856263619479314999034503,
  864826925954988945744103859389332329947992365950611250735204521688785659482383280875904931561564430510975847808708916921438400976939883395930970706564286024041458337172740599450581552064391172510376417454202400110894500466953289584084417228727050702572295776147612766150556255225871345105343278585131146895926729738076474543717841017381497870089942008340252639886803527037229011221661084691966425160550216572751987,
  484551733686591891797443304870812109523807662299328463994374098064071328870242320158589217965336956115992335920588561869161553703478266081096747899732865767191053600955912415512060112259665388409001568549970306698408442125134976672807261114470172323564265220101149680057414215924262774035296010572125318174038326909389867605782412270649448445180061555372245703899133079550310223703834148743313801670357705543992407,
  671207541381234301040522896987349438804678121071321477867163260033600996343208076201617920973268887091711687633477530289985432465682680591280777839595088439963611503250138289133294017936231806967813311918566034741995096050584508849104157052587997903268466895120058153551224419672218948149645868747704141945163574067927520368452133834057457191677788191157092462636763033296415204142776307524872245878231835690244498,
  690962896083113008872291424108363300694816537263193466032754850956138583270676122452188291274794039550839209803764164146420531964679293087659063828199571840310961411578320451103517174054598897172085348324097531724466761044523965289794851956105985856228918555555446913839820987622194197392575367089509699591152485459089442291521687361635844734480668254975936623662034637813082600973008208536619737335457717816076443,
  860581287501681456346882843865867037969241049786148595612298942387725501312392223169555581616546123182840188290520152126838951950105585700840952594418694143918569246367467222938047020793666112616569557946940432359694338050280645883153849488993028518291636187757412781500761745452769959706091415084328106294625662296521052340690928921186755625588081981547500316416395028729154119128466261849711769404052732533073558,
  668599294139414171492467838348949549307517465777877636646383674092882013320742106061261752592499321898768409669474339599431895262550645095419158440482085074499871274728070121188097728715647615684670727521167326503234220527372518969201430647180762015929973060131374194685081168339352416538489224509069538853582191397611314287667087135399878599258523263249949900875610775254768170107724800976255185196799748490753305,
  614600127611677880463733907399707555584986157152790230307166968543155934027853730439906639895922877443179745779606662331273781910948334262019921197046945360191249110577934527599214609453437577107592657852746040144820080497139157604807784561902373626210149537143792144388172046975955329565612668224475249020071146086048705659815067775137716510751881270067866770470296546355776288499230224881969375892825261927965640,
  356778931355211646964692680106553313759770386340034516753066879406915989209409814597579451300767057655516083287785217727256332574746598858122005195547240282213202300400412743084033669588322316167639265980923046566489672140282709429300323468589319887268967979953640971422555146538091843704079252953600395493863347669845135862823707673832762709976995510391309550192443644740101302889280602676272338121692783598417958,
  619832435466106423402367517439840586993139022261056633730669425062749019011058527766057110134587971954113017510921639138977625616039341774608963202330276037562253400875642482215634153922545495897901405140394018754251898248501162990970994868642018073580671606419222160222871947358908598298932270740064388010519090625119925677541184882931610132459195892299193792654055631997194224400155153323678801079694480673414610,
  728379774991596888380841389235777027379252203173770598596666714194212036803721402627698672456617981325288550745976015434103421070840326656243936300808448783935725593992389350001538849589168990898476827905635104546028820155952965431766607606909381001486503779160476714067975164062485714415656910170960820546047631593771363436858850463639152033541734943331332459226782601857573563903654165477446063767596885908386876,
  711323184360479474649099876277852836163098365860718132987725530357855550438123051841700460966906482517205794583378926384038383145233694580507917367241523410512462600342739878885508466566134858160108926702774941720612124221454862887953891076762007987291101307226954044842864878015371292234730469608494056535290377993724778878051861082786532545105378550612909050986074141861566894695506529658087231293640239485204157,
  1115820783142992218253871400144498853756464399215037694977366371438949334978749498586587618084865788011157197326534468390604158556]

private def model_packet0 : ClippedChartReplay 128 261 16 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028366440117/1250000000000:ℚ),(5299531/12500000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(31215623031/39062500000:ℚ),(8429767/20000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8757113833521/10000000000000:ℚ),(15896301/50000000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895820875177/1250000000000:ℚ),(52999893/100000000:ℚ),(2778723/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1094639227617/1250000000000:ℚ),(15896301/50000000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583283496161/5000000000000:ℚ),(52999893/100000000:ℚ),(12873/1000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(33281323031/39062500000:ℚ),(31572451/100000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871707531427/1250000000000:ℚ),(52725219/100000000:ℚ),(1228449/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(40328391/100000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(3599487/10000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩]
  capPower := ![![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 261 16 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3316433821402240495237534930525408188103198479174755287812326967822697950129576805418077409615866565596248868919108488298079676040480857669897648096103968955161998952899583591936969307346309814658099384846105377203017875617492560850326348455100547 (-74458550180772241738587957/19492993750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313766355159775317666345499559878482373839850796853311874045749144932022942539896526609536145052605700772652834646619371686012321426213117304382526409546311188204057019009953807725946602448076927851254568534404322187129002468289779817603359535235 (-74398663271248321049492463/19492993750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347189517035271383643752662177523204856617582389311355008426408568235095566192299876400816621267214165369847283569813786987043779590208979905452317216706080211273164718621439076720327700305846245320526807364372159930105317498367250293763402018947 (-75149058762848507143591581/19492993750000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2847657273503655979945019023287843003537738985370554390156252513216838045691214984128379016376265678707562390082301590215501085478431553487374238679671334887319810407842874635928883502591775616605680169951969643992282423477465218002995858180706435 (-5991453687954736318213634517/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808595873976707899444641483249317379899810746597131668448310847758394868907087133362940085719584309679560017681348277791962942971575429028873329248471101061580043189280297556981986214591405335991975375957313215459957644533717415066198816285196551 (-375750926226123061171475301/97464968750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2288433641989116224465127503353768106461801044740689513492902587741031924273400631095145320642470333049782123205537156850315684898153274583592666142772971106436762098672062464128974425110187198093748194341021883114541316917281770450179989429190918 (-375537321632578236574245537/97464968750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1627225777214650131733173009468927751644865431422720544464301747389739469334742517595247364996095098346561276794379491347996875998799778518818727787835701169401115666248545876938337587339118402302773895019371036447989271696534917821360961749119239 (-5967377990935249311286476873/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1037114834922823731143288639491198924308563436160022999231561504757820532156779116678556814535690573626092033626468250402453131104978309218391687394122881601656293295800680726906710035781954222744103094558865200811864500407965719862417284253323527 (-1189975599232167315507925203/311887900000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2895245512023756815633672901283673285781076850890789340521600606960034492881312563860528913508998776278111822164493179449969877265762585877697116460638005763872702113677028987887274275129170550467632148081399815333554937224354338868819113662300424 (-6003710964469687692974824047/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1882930560264344145752996314804914598557066481926184297426913023062520989933546698635781336320493061008278743401505582492102046456277471461335225890806171917980399871066859706063229072074811491140896376394312802088739763831289304297438829102956808 (-3004962856604238510333580119/779719750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1565520440497544407470356057232511260264980937720218000041378735194960552897285725141547019614486650765225395175267561222681524600911857964413159652819572547395198149270770566682792181856112572482114616722576855151379624895205868308924799813112073 (-750871270775626028318356407/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 951334970705913958910324184788759248073891282295976935416745575303400511116814278295250625436433366533890515263711691266003402520915914972701540255183198340677944910391955192961942592576849467606035682044137099002062596976401749019658825012846857 (-598552851048515621245982361/155943950000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2988258713272183934833757981189062773972375338430369663536041363825197257567574142015203251805330495821425191287527177486169544477406270802523125418729301264008502074473904676395005711953562138536697091002617931448391697744816164440519577632702722 (-46551323975576091695970111/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2791593545841531964300726078640092698220350779994481286937281961515290764830979241594017590595637077658621218241961938843151953547246860204915949644504528078792581120882469539990778289768868534426932764546287860122978430688132384234131175171883266 (-374698396737807189052041447/97464968750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2292020590956171800888977534490575488920148241583964207463337312979091647859106253499169113581969508641403201474795699096304693901511182075336100729785762115198296440967834005824323292669978489543131335709399448236328962563156383216857498623869184 (-46812762104669197050240273/12183121093750000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2426706043294578398116446184602912375759899395169502807987763675083638505627304356120118053407553121442942479311156263636428059714855706847968573766039242143712508575190765855458873861143998002977226659381534701992083452711958777066567988444622977 (-18503848818554968487122689/4873248437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1515558727449446826533346894407213201810068676148399728814088933948926788147342327717727208342244742053392072499731862209913657391639381148258386145429330420685358618497977773779887968163040400247097162112576899461049551695526125862071976328626441 (-374184160088259104167091397/97464968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1690882341655177543246145704442588084622969531066292275587895658754686174844979821363304109277533162217496406166202055639866055611679064753024704520957903729083772311838724474235116419077920043824845885301094292911148975781723368247440873448997123 (-182655855017781425806209357/48732484375000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3303993025567958257908273975683163354099532527329561730428777166981369145677901711331839936274108976327914340032759561553380868097677547741696528909007493092481997861701851741718227106935488941029154519568331240954235908699346991450813482143867011 (-29671695311588096233773/7797197500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792679989396257975276581770775194024871544672507634797075932849275167263600690567111807624130493441076610674050126557639657851015004909081198331234016435917307001049595397806702268282412396382317297558433315360150628822933604283973598697261928707 (-37560396485931209265817131/9746496875000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309184387367131521656938862357807881683764007691577764311208257326496438562629646315778703700735880461234304739436148468251184846743173567740477470035057089741388715560163005089119187762486834573975550520412717837329867587353379039604300297212164 (-5943663237678400193857472547/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2643797031983681575663014398623359841387660617569607918644963594122497557370937368667495331518736856170067585046902648035927149057885893494885740458917731934754591568890740353418997722529354988103463117272952206147800705997953695708202317735522564 (-2993926883137309574682196227/779719750000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2050148812222937886861585175330709107952195673064640854135853296852179014025833192076669313184706166917961568181584818662503822122387232068178202715895347919256834819887629083187836842119474112822493762586207594992537937666688375466639988877594884 (-187881956195884019524707657/48732484375000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2614320136493606692531384919799143467737338892940161264227956962519415312572615487974287968162798817781271552949777311847208516451732580523762233067605280234010538347687845107493449241673463583616958048653517354375891750434255862243466543215816964 (-5969716643116795414145332473/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2012885238691142298031209490665510054851186960550950569679501131629113427329799489793833708536419146585717594832299616358913095910118956315083574084733358731704732272835943862150202007303735642264700752908935435581695252760796899386478915568668932 (-748830530070750865636110351/194929937500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1826819244858591744821725391890515495399859492889675147788791638277766055756668208855314353305241635966855705277861120319198332276639667478420006237906559989889760825204170360494471277166360390413895688902259703210766967877703922587193447207088389 (-5998222080626912523939517617/1559439500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2321238892511522055234760507450165293668976779615998590523897250966866788689870307537410761983997550947513456840499010429748442063353650988381107021266623036018806197214884362712781874573670051723964660324241408920060934545111308726140061050753285 (-1498294759647925100437856049/389859875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1655120373717347488276274772083631919414229682978644319435808405969334078185255962798776240045926277647541944120587637315111045021396035611186951175958102160898743905513023568806936619488267411249679700156245630560901400492235384398583128620376325 (-1197878879338982824525640931/311887900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2051238850254194049731831134643389224035409784044378535931413517470930485352540604901504265489691820702212848553872538270517127723062966550620291893988568218618978039727813253615341341950434042777364258091091515229547405252693575243981442267529477 (-373753753561408885068453621/97464968750000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2477599533218876842544104991585107519108024102755646584228976241105848463862899048066224002444909126224446355760396482640523333149554513795949360700359738818575535902942882849323279878101682109636003403591606833248369506346954717938881693885071618 (-23426848936494801482199267/6091560546875000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2766893813847850933431808600564238736641034991604104307189015218647688889056503998157893692088914972098561938907564487568676411789048699618789698079217997535280703084210291389401332740319948115534487182849900319362143883399162761020371096513704065 (-367888469586911974185655941/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1959456053950221373536526542287463876009373282723837384027938498466659597170471973791425796221077430997443507405765828526747743735982984547406692876494979124272552518426894698126954333997499805947610884100159680855603782029020828626085845952381191 (-747609407080386974400481587/194929937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2267628473222069920047205614854792851783018929030736816668745263686677357863459751500363325388855303527492449976624640466479739224904160061227564964088294422712199559012844514536004436327250189272107318644646163657867122988900205918876369735180419 (-191489399625048198266369841/50304500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1531729860608024099286382248377081510981747978991432535490630522182395310698951365760937336735784869006036844265512452609762823833637283855590312860306944873659944558763092520151283309875469631659717277346631490955634388025344827083072596297945351 (-5974934336331126884003379591/1559439500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2642527973393061063894208632640515594720611378932256559554063412855309294909986933819248377042622971553627505140002146016597002214542507372502171031684023614908816111896423201136391961720664259090238335536041550714484138106226718513165162107810056 (-749767085990405564831142747/194929937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1944939994905292717998578144711966830364721425259229631025238527895016639440581866879470743847885330849816340637413911043740949834404892827149564246140635891169841975944406850723423752037069503865563659058427090540793632694090127079204781069861129 (-2995136056625802086127646983/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464022842056561707213035348369948663041970282191847132213696337662020966660121559813080516389144519631507080265458908253369511886362215903569334150844067350514642354167229572196997662347533849555497089354803107583847440043796041005172983997153545 (-29909521272118176885595461/7797197500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1372340951564748875738947444642386676456460917988813641356326872662449549018837791891198038597279526878868267196661705519557860620074172485009288984691054409362708772621472330405318074562836998429122899038429350044948258736828494035795314929500418 (-1493858373807748753867099989/389859875000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (100609/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤261) (j : Fin n) :
    Fin 261 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough261 : ∀ j : Fin 5,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 5,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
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
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex_packet0 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h261 : j.val<261
  · let offset : Fin 5 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough261 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3316433821402240495237534930525408188103198479174755287812326967822697950129576805418077409615866565596248868919108488298079676040480857669897648096103968955161998952899583591936969307346309814658099384846105377203017875617492560850326348455100547 (-74458550180772241738587957/19492993750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313766355159775317666345499559878482373839850796853311874045749144932022942539896526609536145052605700772652834646619371686012321426213117304382526409546311188204057019009953807725946602448076927851254568534404322187129002468289779817603359535235 (-74398663271248321049492463/19492993750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347189517035271383643752662177523204856617582389311355008426408568235095566192299876400816621267214165369847283569813786987043779590208979905452317216706080211273164718621439076720327700305846245320526807364372159930105317498367250293763402018947 (-75149058762848507143591581/19492993750000000000000000:ℚ) true)))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2847657273503655979945019023287843003537738985370554390156252513216838045691214984128379016376265678707562390082301590215501085478431553487374238679671334887319810407842874635928883502591775616605680169951969643992282423477465218002995858180706435 (-5991453687954736318213634517/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808595873976707899444641483249317379899810746597131668448310847758394868907087133362940085719584309679560017681348277791962942971575429028873329248471101061580043189280297556981986214591405335991975375957313215459957644533717415066198816285196551 (-375750926226123061171475301/97464968750000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2288433641989116224465127503353768106461801044740689513492902587741031924273400631095145320642470333049782123205537156850315684898153274583592666142772971106436762098672062464128974425110187198093748194341021883114541316917281770450179989429190918 (-375537321632578236574245537/97464968750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1627225777214650131733173009468927751644865431422720544464301747389739469334742517595247364996095098346561276794379491347996875998799778518818727787835701169401115666248545876938337587339118402302773895019371036447989271696534917821360961749119239 (-5967377990935249311286476873/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1037114834922823731143288639491198924308563436160022999231561504757820532156779116678556814535690573626092033626468250402453131104978309218391687394122881601656293295800680726906710035781954222744103094558865200811864500407965719862417284253323527 (-1189975599232167315507925203/311887900000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 261 16 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2895245512023756815633672901283673285781076850890789340521600606960034492881312563860528913508998776278111822164493179449969877265762585877697116460638005763872702113677028987887274275129170550467632148081399815333554937224354338868819113662300424 (-6003710964469687692974824047/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1882930560264344145752996314804914598557066481926184297426913023062520989933546698635781336320493061008278743401505582492102046456277471461335225890806171917980399871066859706063229072074811491140896376394312802088739763831289304297438829102956808 (-3004962856604238510333580119/779719750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1565520440497544407470356057232511260264980937720218000041378735194960552897285725141547019614486650765225395175267561222681524600911857964413159652819572547395198149270770566682792181856112572482114616722576855151379624895205868308924799813112073 (-750871270775626028318356407/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 951334970705913958910324184788759248073891282295976935416745575303400511116814278295250625436433366533890515263711691266003402520915914972701540255183198340677944910391955192961942592576849467606035682044137099002062596976401749019658825012846857 (-598552851048515621245982361/155943950000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 true packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 261 16 4 :=
  .split 1 false packedTree0_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 261 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2988258713272183934833757981189062773972375338430369663536041363825197257567574142015203251805330495821425191287527177486169544477406270802523125418729301264008502074473904676395005711953562138536697091002617931448391697744816164440519577632702722 (-46551323975576091695970111/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2791593545841531964300726078640092698220350779994481286937281961515290764830979241594017590595637077658621218241961938843151953547246860204915949644504528078792581120882469539990778289768868534426932764546287860122978430688132384234131175171883266 (-374698396737807189052041447/97464968750000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 261 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2292020590956171800888977534490575488920148241583964207463337312979091647859106253499169113581969508641403201474795699096304693901511182075336100729785762115198296440967834005824323292669978489543131335709399448236328962563156383216857498623869184 (-46812762104669197050240273/12183121093750000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2426706043294578398116446184602912375759899395169502807987763675083638505627304356120118053407553121442942479311156263636428059714855706847968573766039242143712508575190765855458873861143998002977226659381534701992083452711958777066567988444622977 (-18503848818554968487122689/4873248437500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1515558727449446826533346894407213201810068676148399728814088933948926788147342327717727208342244742053392072499731862209913657391639381148258386145429330420685358618497977773779887968163040400247097162112576899461049551695526125862071976328626441 (-374184160088259104167091397/97464968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1690882341655177543246145704442588084622969531066292275587895658754686174844979821363304109277533162217496406166202055639866055611679064753024704520957903729083772311838724474235116419077920043824845885301094292911148975781723368247440873448997123 (-182655855017781425806209357/48732484375000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 261 16 4 :=
  .split 1 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 261 16 4 :=
  .split 2 true packedTree6_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree9OK_packet0⟩

private def packedTree11 : ClippedChartTree 261 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3303993025567958257908273975683163354099532527329561730428777166981369145677901711331839936274108976327914340032759561553380868097677547741696528909007493092481997861701851741718227106935488941029154519568331240954235908699346991450813482143867011 (-29671695311588096233773/7797197500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792679989396257975276581770775194024871544672507634797075932849275167263600690567111807624130493441076610674050126557639657851015004909081198331234016435917307001049595397806702268282412396382317297558433315360150628822933604283973598697261928707 (-37560396485931209265817131/9746496875000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 261 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3309184387367131521656938862357807881683764007691577764311208257326496438562629646315778703700735880461234304739436148468251184846743173567740477470035057089741388715560163005089119187762486834573975550520412717837329867587353379039604300297212164 (-5943663237678400193857472547/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2643797031983681575663014398623359841387660617569607918644963594122497557370937368667495331518736856170067585046902648035927149057885893494885740458917731934754591568890740353418997722529354988103463117272952206147800705997953695708202317735522564 (-2993926883137309574682196227/779719750000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 261 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2050148812222937886861585175330709107952195673064640854135853296852179014025833192076669313184706166917961568181584818662503822122387232068178202715895347919256834819887629083187836842119474112822493762586207594992537937666688375466639988877594884 (-187881956195884019524707657/48732484375000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2614320136493606692531384919799143467737338892940161264227956962519415312572615487974287968162798817781271552949777311847208516451732580523762233067605280234010538347687845107493449241673463583616958048653517354375891750434255862243466543215816964 (-5969716643116795414145332473/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2012885238691142298031209490665510054851186960550950569679501131629113427329799489793833708536419146585717594832299616358913095910118956315083574084733358731704732272835943862150202007303735642264700752908935435581695252760796899386478915568668932 (-748830530070750865636110351/194929937500000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 261 16 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 261 16 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1826819244858591744821725391890515495399859492889675147788791638277766055756668208855314353305241635966855705277861120319198332276639667478420006237906559989889760825204170360494471277166360390413895688902259703210766967877703922587193447207088389 (-5998222080626912523939517617/1559439500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2321238892511522055234760507450165293668976779615998590523897250966866788689870307537410761983997550947513456840499010429748442063353650988381107021266623036018806197214884362712781874573670051723964660324241408920060934545111308726140061050753285 (-1498294759647925100437856049/389859875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1655120373717347488276274772083631919414229682978644319435808405969334078185255962798776240045926277647541944120587637315111045021396035611186951175958102160898743905513023568806936619488267411249679700156245630560901400492235384398583128620376325 (-1197878879338982824525640931/311887900000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2051238850254194049731831134643389224035409784044378535931413517470930485352540604901504265489691820702212848553872538270517127723062966550620291893988568218618978039727813253615341341950434042777364258091091515229547405252693575243981442267529477 (-373753753561408885068453621/97464968750000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 261 16 4 :=
  .split 0 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 261 16 4 :=
  .split 1 false packedTree11 packedTree16

private theorem packedTree17OK : packedTree17.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 261 16 4 :=
  .leaf (decodeClippedLeaf 16 2477599533218876842544104991585107519108024102755646584228976241105848463862899048066224002444909126224446355760396482640523333149554513795949360700359738818575535902942882849323279878101682109636003403591606833248369506346954717938881693885071618 (-23426848936494801482199267/6091560546875000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 261 16 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2766893813847850933431808600564238736641034991604104307189015218647688889056503998157893692088914972098561938907564487568676411789048699618789698079217997535280703084210291389401332740319948115534487182849900319362143883399162761020371096513704065 (-367888469586911974185655941/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1959456053950221373536526542287463876009373282723837384027938498466659597170471973791425796221077430997443507405765828526747743735982984547406692876494979124272552518426894698126954333997499805947610884100159680855603782029020828626085845952381191 (-747609407080386974400481587/194929937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2267628473222069920047205614854792851783018929030736816668745263686677357863459751500363325388855303527492449976624640466479739224904160061227564964088294422712199559012844514536004436327250189272107318644646163657867122988900205918876369735180419 (-191489399625048198266369841/50304500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1531729860608024099286382248377081510981747978991432535490630522182395310698951365760937336735784869006036844265512452609762823833637283855590312860306944873659944558763092520151283309875469631659717277346631490955634388025344827083072596297945351 (-5974934336331126884003379591/1559439500000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 261 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2642527973393061063894208632640515594720611378932256559554063412855309294909986933819248377042622971553627505140002146016597002214542507372502171031684023614908816111896423201136391961720664259090238335536041550714484138106226718513165162107810056 (-749767085990405564831142747/194929937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1944939994905292717998578144711966830364721425259229631025238527895016639440581866879470743847885330849816340637413911043740949834404892827149564246140635891169841975944406850723423752037069503865563659058427090540793632694090127079204781069861129 (-2995136056625802086127646983/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464022842056561707213035348369948663041970282191847132213696337662020966660121559813080516389144519631507080265458908253369511886362215903569334150844067350514642354167229572196997662347533849555497089354803107583847440043796041005172983997153545 (-29909521272118176885595461/7797197500000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 261 16 4 :=
  .split 0 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 261 16 4 :=
  .leaf (decodeClippedLeaf 16 1372340951564748875738947444642386676456460917988813641356326872662449549018837791891198038597279526878868267196661705519557860620074172485009288984691054409362708772621472330405318074562836998429122899038429350044948258736828494035795314929500418 (-1493858373807748753867099989/389859875000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 261 16 4 :=
  .split 2 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 261 16 4 :=
  .split 1 false packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 261 16 4 :=
  .split 2 true packedTree17 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 261 16 4 :=
  .split 1 true packedTree10_packet0 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree25OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  rw [show tree_packet0=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S8CompactSplitPartTbjcGrouped4Support16 (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100609/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (100609/32000:ℚ) (12601/4000:ℚ) (12601/8601:ℚ) supportGrid310SharedP12601D4000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP12601D4000N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def supportWords_packet1 : Array ℕ := #[1018564835857966615087387924882461599081107954362669636395684279605381450755450548250272780860350899268613714478194767994044985341536465332256075549435227203786080469194368921998085368001984705131401381690796647158896935652404277175457606878938762235649862312191984695264862860523462465862099350529620403695600605306362373814403639289726407712850335649000256915308810683621062372374061876694952969998027124393139760,
  513655677521466835151512670137559365813877675520239892381199056430063739586659551666944916088575597813944118279514929795302764216741945892825939565286623494622119413753739935543641329192127866195815464175632147862863973801478242850619065929171961020606636861176246100506715156879554515101157155282096845345026623469344406057177880090749756283847789710348136592424359907839171885961466051863239250461093311869137250,
  823813317757852052834738124870130163874155878982740998882222727783162452874449388657897782354231294031399765947615240467252480776603777927769041703929565413730665174071254942754026809869736724355981669308014292697372537684794860786873935990021877488357451670216450251532936824400638831094405644345128661756110859277520021426957746644868584964634518242946628935252505575634392330633379637615643395809330360961854401,
  593279295155188154657012607526599106047779504815078537249130475326999738873021730799209745664278298928100796718438615465066170662633752283718829304946937121117443756685823677937321984177708351733231241151204622526058148385083144851985659508194403058624316743088627715972906734171096477132826963611989714991818297579417486911457224590077798272516800855934195872824221199490718961302811508127804237312914271441317658,
  473644343724111502589005379842977107471358236247580024610517954061059961917980053710533965021219968106152219731458284316838556283730387567012584157417868751510314101644117427254504552718878929709803001818088114115911938790319164534088365250188596545489588230611460953828546562009074918396393101586029004818667353513995074739824272090771131015794708859881129911823661928834756071625318431871637527139150825335229179,
  370891169632616900324437034587122413843137404963527449265493725606332963082402010741931350415204695433787946686452417600167731592687822862954108525355375621519127288987505616342653374078379608346205627213809488608245544324913254004079093432502222918166609308894375644395261487367272242447205640740414944904344199122579427255481175378411417950168547313958149204522028110255187536275705505041752579924123981444595311,
  810037634162642351925090157891760120164266692614210470762858136646764367759360513043986961550101740175080473173093672908590759752143602552334442881670196572771345338666474521938678823311974088661972730306906966943708871814601994226728407172921575444175222622043686625029485603973056072757880839266250353837200321770369167623509186014231387344495037469060359200553246575513438772463320255529491032120479622851587556,
  3934247257095916426515503644466140725576916511304022]

private def model_packet1 : ClippedChartReplay 128 114 12 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7673370533521/10000000000000:ℚ),(14984243/50000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(40328391/100000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(26259429/100000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(3599487/10000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(50688297/100000000:ℚ),(26259429/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1304092626111/2500000000000:ℚ),(4573031/10000000:ℚ),(4573031/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩]
  capPower := ![![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 114 12 4 :=
  .split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825904908077033071624292182177317080564117620587930154702857800057352790317515083457290832388751718362361927003926537649583664542093162749211500375295777095642386295414683496437137570546521479893765219705048834183505702652658506136815691047043328 (-372108064828739981888207763/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2760320245588148982344655422715689002266815842333200948388538406023146252477935850135475236447137369688997905058068926628859546180893356840517532676758490984356182408699603674959035848031589133697879085471722309723960968290411904439649067330859137 (-369888568991765409595913853/97464968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2370396797257281375616281092301454842250406785354073270063604517273615538429096861647705656037559162307372769696829507002344452700921924215769541189894638201455076869996581317942087158145159311669700690524305783176098574521119809072366063539650820 (-5958706492341022541157607587/1559439500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2152375776836379646338839663338085543019184802443302464474260559557371654879391965727113889358623999492835364979556450720691077622964818552132308900043981008153419061688107253267957144273657501840395515845386612429087495738097430229681213252423809 (-12118965761007602632409523/3144031250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2068320740415350213866593329284740185071663688224597614896600912593717595815170914660550007723238992515228952680984317790853771623707460825398533280857964797457891650592389581762112056002155001186076263085808585206844486461392708730690036481998977 (-2974104647445160939768518939/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 468810852425790579454412085376574899886643597226462404205117801957838395867698474295333207356450241951979415316914751497141399802284480845262813360068381628311645878174180583753237729269068601147234975982049866832129301699722897385068587075485825 (-742961886460192681635910557/194929937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2160872806790654097997735896450167177164876078539916939118819494003892425094631144129598147962470986937278721203977370806601610370583851108526015770945264302159489381297608414629010280405904860147394469291715263178506495113086393409511113218232449 (-93196623035797166532355419/24366242187500000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2148692584457880755678583233839682553766049761744451396790560040437883564959776036966990128127778000280791466004654110729398404669186195951060779214742999470683938743063265663863555206677360194940828852714590514848781444516522278171494081646452865 (-374820144282248521279503897/97464968750000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2020255087690014255392071476207673760702185170188996851920357743707267581973543606936488184551389631094305032980801817404108372614717090761105470875000676235756624066206950849539498689195989386727343055962280296804207677191222981856299340319244550 (-5968353281992226677414645179/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1655534910630235732707318361374963268907957450039927501987575187914346053610529002153455992171172439899208915397260062948486375856145256186518580215869555898220636237810317482940561518810884393732028375495780271485453766940676750315827471553208583 (-239050600645279270297141497/62377580000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1397373276825201494728442423555146889546064005849293331957264449822662464900850788468490142577040336647038208719004422614484330733712512823583523259656167898607598968000624728939834973400531329077995046453253116479662553059707127213039037645299841 (-365532342976702167200924427/97464968750000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2072837929489655114971404300973124586011380341370021970030713875002007964186784113206395790310947526245764893447619632631359609241537601184460412681415019205674202715764251555858935173521051646192453862261175632876881691426220473184544062351102081 (-93874911417744609221649489/24366242187500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1141251925201972067091313301579890070772576516176719163526393448787593129969917509566397013018245964493063450006622743706601235179758157521102963035898423916604487586531127884757903093238873458005482957277298204037607128977194255107683485331517702 (-46946612246668230746794491/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054946668332227305427315115653029993835946329490091493851897026743689755062435503571773281085672120974081015728828486055697832788796645938914760363168916441355788579570944616327926609671750522662920840478596342907387326188274636714525680093712647 (-5987979370886872584656292333/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1410648251683810755299851290608146624677486700609956176232590471401077387898819736236638662097478752327302352251632109821555548177367761370188634526897333629939769859706321829337378146545494057103664672814522696188453316132580585362308998436262017 (-73111831783161743011672947/19492993750000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2384341126158452984028640333529120984609455906270718721264965800369837331811972643518882562225714996684877502046345260425576198225224000801006792134331739100222430070285636085530439084093609680812732645959517962596760847648136168819898186939793664 (-6007230674803095686444199519/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938565946139950285812909990251700298731010263348903459180205693296631549411239755793856022013403501771678253736565943073076378353584264131137212182218378976537265974755963776109696126013296589594834926468315732393005759646307607328439933598142593 (-5957450075119522518172676031/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2044398118619344133009841733018438288554602693394783198568762035904627650444366917610563431596343575298468234636669510735246324363862791234466470719212789162254188642925151584099531370065875927972260808074867282571637873500622019863714570831323265 (-183956833896603100797247047/48732484375000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2032814162639686132448719790465715470187146773783271543725567342322882531799500815408643189697446708065032666286714243196508101247389697182900575264401556144626683103444935817065305536002994791216726257974785670157812927630734874759201657319805190 (-747676212754344134351852067/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424993885656729657308504555074920738097240498518710816774299021322431250979734983479983272751000501843974494396278197835199977877120818138251810883541773640310285892029685941897786756289503915393209151442102407453064514131424270256197906311659783 (-5968354258422569875639759299/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 871728281319556140291618976779452176215393233383596156308814552301253782556884912770591491131775535179874220629627097804021855574560641582833259296518595088661026496698111695961792489721212860388814926037281994448411716306679018112614595505119496 (-2999969250783856993564695819/779719750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339344267446092929993282058341311697453360745830243459061577662165782740083904370629998843089797791832169007073866452723888931071432060160842976232506018137680050396836650617947757959031983501030221256333658326736741881489914070051509635077914753 (-370928490811559318922288963/97464968750000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (100609/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤114) (j : Fin n) :
    Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough114 : ∀ j : Fin 18,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 18,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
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
  by_cases h114 : j.val<114
  · let offset : Fin 18 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough114 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 114 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825904908077033071624292182177317080564117620587930154702857800057352790317515083457290832388751718362361927003926537649583664542093162749211500375295777095642386295414683496437137570546521479893765219705048834183505702652658506136815691047043328 (-372108064828739981888207763/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2760320245588148982344655422715689002266815842333200948388538406023146252477935850135475236447137369688997905058068926628859546180893356840517532676758490984356182408699603674959035848031589133697879085471722309723960968290411904439649067330859137 (-369888568991765409595913853/97464968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2370396797257281375616281092301454842250406785354073270063604517273615538429096861647705656037559162307372769696829507002344452700921924215769541189894638201455076869996581317942087158145159311669700690524305783176098574521119809072366063539650820 (-5958706492341022541157607587/1559439500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 114 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2152375776836379646338839663338085543019184802443302464474260559557371654879391965727113889358623999492835364979556450720691077622964818552132308900043981008153419061688107253267957144273657501840395515845386612429087495738097430229681213252423809 (-12118965761007602632409523/3144031250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2068320740415350213866593329284740185071663688224597614896600912593717595815170914660550007723238992515228952680984317790853771623707460825398533280857964797457891650592389581762112056002155001186076263085808585206844486461392708730690036481998977 (-2974104647445160939768518939/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 468810852425790579454412085376574899886643597226462404205117801957838395867698474295333207356450241951979415316914751497141399802284480845262813360068381628311645878174180583753237729269068601147234975982049866832129301699722897385068587075485825 (-742961886460192681635910557/194929937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2160872806790654097997735896450167177164876078539916939118819494003892425094631144129598147962470986937278721203977370806601610370583851108526015770945264302159489381297608414629010280405904860147394469291715263178506495113086393409511113218232449 (-93196623035797166532355419/24366242187500000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 114 12 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 114 12 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2148692584457880755678583233839682553766049761744451396790560040437883564959776036966990128127778000280791466004654110729398404669186195951060779214742999470683938743063265663863555206677360194940828852714590514848781444516522278171494081646452865 (-374820144282248521279503897/97464968750000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2020255087690014255392071476207673760702185170188996851920357743707267581973543606936488184551389631094305032980801817404108372614717090761105470875000676235756624066206950849539498689195989386727343055962280296804207677191222981856299340319244550 (-5968353281992226677414645179/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1655534910630235732707318361374963268907957450039927501987575187914346053610529002153455992171172439899208915397260062948486375856145256186518580215869555898220636237810317482940561518810884393732028375495780271485453766940676750315827471553208583 (-239050600645279270297141497/62377580000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1397373276825201494728442423555146889546064005849293331957264449822662464900850788468490142577040336647038208719004422614484330733712512823583523259656167898607598968000624728939834973400531329077995046453253116479662553059707127213039037645299841 (-365532342976702167200924427/97464968750000000000000000:ℚ) true)))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 114 12 4 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 114 12 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2072837929489655114971404300973124586011380341370021970030713875002007964186784113206395790310947526245764893447619632631359609241537601184460412681415019205674202715764251555858935173521051646192453862261175632876881691426220473184544062351102081 (-93874911417744609221649489/24366242187500000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1141251925201972067091313301579890070772576516176719163526393448787593129969917509566397013018245964493063450006622743706601235179758157521102963035898423916604487586531127884757903093238873458005482957277298204037607128977194255107683485331517702 (-46946612246668230746794491/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054946668332227305427315115653029993835946329490091493851897026743689755062435503571773281085672120974081015728828486055697832788796645938914760363168916441355788579570944616327926609671750522662920840478596342907387326188274636714525680093712647 (-5987979370886872584656292333/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1410648251683810755299851290608146624677486700609956176232590471401077387898819736236638662097478752327302352251632109821555548177367761370188634526897333629939769859706321829337378146545494057103664672814522696188453316132580585362308998436262017 (-73111831783161743011672947/19492993750000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 114 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2384341126158452984028640333529120984609455906270718721264965800369837331811972643518882562225714996684877502046345260425576198225224000801006792134331739100222430070285636085530439084093609680812732645959517962596760847648136168819898186939793664 (-6007230674803095686444199519/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938565946139950285812909990251700298731010263348903459180205693296631549411239755793856022013403501771678253736565943073076378353584264131137212182218378976537265974755963776109696126013296589594834926468315732393005759646307607328439933598142593 (-5957450075119522518172676031/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2044398118619344133009841733018438288554602693394783198568762035904627650444366917610563431596343575298468234636669510735246324363862791234466470719212789162254188642925151584099531370065875927972260808074867282571637873500622019863714570831323265 (-183956833896603100797247047/48732484375000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 114 12 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2032814162639686132448719790465715470187146773783271543725567342322882531799500815408643189697446708065032666286714243196508101247389697182900575264401556144626683103444935817065305536002994791216726257974785670157812927630734874759201657319805190 (-747676212754344134351852067/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424993885656729657308504555074920738097240498518710816774299021322431250979734983479983272751000501843974494396278197835199977877120818138251810883541773640310285892029685941897786756289503915393209151442102407453064514131424270256197906311659783 (-5968354258422569875639759299/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 871728281319556140291618976779452176215393233383596156308814552301253782556884912770591491131775535179874220629627097804021855574560641582833259296518595088661026496698111695961792489721212860388814926037281994448411716306679018112614595505119496 (-2999969250783856993564695819/779719750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339344267446092929993282058341311697453360745830243459061577662165782740083904370629998843089797791832169007073866452723888931071432060160842976232506018137680050396836650617947757959031983501030221256333658326736741881489914070051509635077914753 (-370928490811559318922288963/97464968750000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 114 12 4 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 114 12 4 :=
  .split 1 true packedTree5_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 114 12 4 :=
  .split 1 false packedTree4_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree9OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show tree_packet1=packedTree10_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree10OK_packet1

private theorem numeric310Signed330TailsG0S8CompactSplitPartTbjdlGrouped4Support16 (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100609/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (100609/32000:ℚ) (12601/4000:ℚ) (12601/8601:ℚ) supportGrid310SharedP12601D4000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP12601D4000N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S8CompactSplitPartTbjcGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S8CompactSplitPartTbjdlGrouped4Support16⟩

#print axioms solution
