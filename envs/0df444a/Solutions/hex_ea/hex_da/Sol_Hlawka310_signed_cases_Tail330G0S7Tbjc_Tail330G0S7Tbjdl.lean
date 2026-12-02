-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S7Tbjc_Tail330G0S7Tbjdl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:12:32.410651+00:00
-- url     : https://prove2.me/submissions/f0bbd52f-741d-49a6-a6c8-1d667ea6ff2b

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

private def supportWords_packet0 : Array ℕ := #[716301170153220655180408025133168559961038815881509679964798084930177379930271481846452085906155861929819627609725012893470851561122346149153966367366496779601170960228947750184765462036604926073813648670341268887533436229572159501152828255083079383780671612827383403793047174638113206686788418894075809731596055875195058438403900676540943582583925321071965062378701851391867552163158369662246881261823806635233533,
  696063628834382643432204406354533703349121699005660558589348897590708717849267604206128026051448499185249907130483193455686379797695838990299176524526774714591101855121305392236919378316502911421471275986933412223609574168474123671160724466615803678406819563240277990478741916395909880311822416027813031807282419857396407677009711562685558250238829079174738748269478372285500471141723816649549805399210353777618952,
  583559843809705654873284464464722401565025723161477260270489941063576969229729770642422290186820988048208121906472555052536221748433440226475583193404321636643826091789153184047916365009051870185728557584801573517660549811116305586189996565434113174807977730943069490049354316825477662566356608854085141347667788666460956894273943831499017287944344981454589682425142373777457203716882473180020191523240583152350975,
  533045705269550217642818422514452245411683633480537510318822554083609936651560595173218790218867495291662721601858097303895086634877199027086540073339386381801632678250506254622088857158696674577645886591339520305512347455032652601535581612930940234290154454978178918771447826753033027047545476658360046031434837104809423406248077737415073505794341137129876014018516857414354626546677446159036922314583712567402673,
  1012112409471308339360741855315195545701685563913434238805492468032321870921051755970025999232125011320325063631863270522608107777654416482333194818735622220043319784642337009347516186948862883101988584291625846488587304143231268790830581153795431551094986241738281850678371672489240796401300978454914293669306152441686070230219257275173297937839092872597240114742549615743918175374468008054410406415789818901638486,
  700664677009088527019514375715256033920868002337223894414788677479796790517133893831955740522865979101960940264857366477305340270091706444052319847776210675620961401330868934254349096439581142773005612941102933359665043082556021699005206140569614935640580187806294103326450894250917548545288066185446745879350243216030078835827108996112744551364684978690194595093931971635573233828391256927361339799748745028052279,
  941282876444260771814749266801358223753339465122499178217987248854788269954026503691425468357886313905453047779368180344723199247793058855707327590332063521088666631042695329175074726498761964588185844438259096954352616756295889917987721879815917316970027077921599779507764635979353410768250077545501131374813643401665505223656224711889933486467105557901269111996876544586093942771131647280607510979283651143657884,
  495410421864199762406256479705559673371706105506390004077021602894853592105504785280733166261145686617196124155165303721785215381107732778633963191935689758103439761140699872489772709944387654443820925299002294658184205247737814448333253621919976194217855958806712701038573368328187593998698763412610971886758461624456102682691823496421951502468994628044869298592709444378213000243717272998928933957380902215829919,
  1052240104692023056476005778818033345361897586539323412211079633642088571104831130647144640798287986180900468813093769343348226144359981735343580282763504335735805360869736509635780410471482578134657223983231607072551403754068008510516545136513144736776398546826901753953689236841044193963292101983996639215044376299483585400452136444669746014999413885328387710632660909270639060120198040667883267860444581042907100,
  436892304586319484566573201634057811769612347682217443388462921399053386165224351627159931385333350552153950394356074969293126811206613033780003037401865320642744270170879378451942080906569637844830162687255113595198610652016694472407867615788823699581927250722934362969561866488418500944294909429986556188580016485394586228074837227427125460567963075228783348580089198317283000337348900724292465019090152330084269,
  667687824567614401305218722768764870221900033387646802038901713870297699570300387436339085721706424386302631630291135412051343095897404291861793153059392571636451481577396730721841118178406101589684718014862771000612302236415951500923241533317657130322834868298535554312640039141169745473859342212583012708519524908856953424537179707503473303205102675968895171648304622679213913230156908011200316860860453801571369,
  428818127655057501063930447569778200224540046144491271132542320258110257904468176032592747399409982298898846063599514350581234726132717636283786441830132232203705617739367891720125013291803236428769193426061482066621936793821717876142539003088487314379955191058492101002659196739547878726757298098280642044894202300535960626690988593391110605632549200193275367416268334325564586578321278721008766342759508277166134,
  944412433498489037882617754047673863339688245688320169025287146194057483755055733524500090200607252459714737754690540364906983483402852389770191268294330373595601431757236403988720090678841250325687725114768192052780556953099651694154474509838072695662008074220334988893083964764206012288002600491008066614827218631669089352560896634099800176939909868330071376636364023547670327312249963073760717763094556341370700,
  1055552893205303662486567402238850296993272237270457423531594362145603057845469779404665273459981504831187813499567823862112003539720175787284587843767979814755009785291587536098184758911569372872996607341336007148370220859511346412310292973447754055668191894655481724706616542438907630356964658487519780193231245643445893254088801502656783698989305099427425115626604063587742804634401161389829547205828642305040003,
  393152686649630668658829828093497652173276749063764918197983099570646739776506761790988532576666719235444194145508992925613071289221183077421407147516792505710884925341916802941437555569016007788944950038031387455502542356810277667629805580091126325919286849262214611048311743942615370293786139643865861146148488489999335471155250782150990896592439706006660537534373768230248516535473644243706170054916883552755875,
  720066206670899794869526230363569719558621899758590702293578419960044442783558532918666091787545810331684377832271289524231437713771272191030298549150964611442408509220827006473357343123316378863991011406192482689754821975364855395472309274281386212728127393603977870480652832368863764959505100530512219466339754792664081360325713117292178722745425588864289715168324938601334853037274886030134254373383819302182703,
  667507653064845136726010415201565960627720517762608159764084403627796971256956469236869893479584875745147761429079780984016403643562751413805914812967175484549775683377536182433830327041492745808273160079791711893122728591627911491124966034265375704155505621989316489656091033973246772307439058618746840060552850134077880263855258918951048847570485218559699065498992000869344981261319793637226940054943373193053914,
  134777060433573443392662590726202940595467866298851491103546885725378240500881683525896171931764209373724677830576410922692113485047363710814118640704466490]

private def model_packet0 : ClippedChartReplay 64 278 16 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028222032079/1250000000000:ℚ),(42462283/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7989003614043/10000000000000:ℚ),(21106323/50000000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8755114964043/10000000000000:ℚ),(31875509/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516975917791/10000000000000:ℚ),(79133/250000:ℚ),(11493301/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167098954799/10000000000000:ℚ),(1657783/3125000:ℚ),(698917/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973345054799/10000000000000:ℚ),(13193023/25000000:ℚ),(494093/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(875511496333/1000000000000:ℚ),(31875509/100000000:ℚ),(1523121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167098942791/10000000000000:ℚ),(1657783/3125000:ℚ),(325203/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(20192577/50000000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(18024137/50000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 278 16 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3305840716739150013018091836033461439429546373756163071589915117101867484059557956145902656851461933468185442704576047537615024885979760750873932289549555773769631490489629962845359776506602477233542477839588911453635467757373024541684761484152963 (-158024353694225442561/41502800000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3304420325477221606047162576413668267480962739560784526858658001955554902474217141661979989183754048049079804757110128296434469999433955734802801584527570884670904298562480312559731645826957612749705492994027659400727255889759496802250803203166339 (-39489114326624970660126267/10375700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291641049769675635454885823495893593178070939530401630427382218413525174267500694491769071797259398222866203791255450575794103856403497166655418598219729336934660850602659361248695377955846087429910813458462304602624773056152262073399294363639939 (-196681986334092602434722297/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662513809886666961842695793250377492931429606744171381108386954246761388468752298310681568894885526158606705818743288301208949379938528927083085334371332207556730261326022740595077502712040679088144165969476418101717513882849320375021128789967111 (-197302158098775511797534519/51878500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2696716400136732171555080611777975766568348907158955474515759781001001468896825479387722303745214430610164812149708566513643416553071248738741143325541547515465351097369919462585292115164644269749949077051935491254895247761454895373663754850783496 (-19900809439337323311222789/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2055037274257111893113780738575561416471108693195417879539491228887533558884010796814756896245031517943479187327224561596531104626808339631102729590763627782214808154017977336936729364770847351892695357452746590789445226070526132812058163734761737 (-197451930380114582692866393/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1465879441278285301082588740752547626430955175770914535222353322893433687233977418376749511237929278787514152382480549757052202065858820874483249627471830416727417787815720063297401102544018519115756090912999956774211232355800409174029357570199817 (-49297759167014433572574381/12969625000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2165708601929580082557542215329703726955558221643922540363830752902508277841774478923887335476078743110520480045407984169137915631716277028140308340186079594516301239380036775641450298574458525775388962430887444458900647447132936219656045570515208 (-199348836749335936672110639/51878500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1661238381147240481511823393530626190611702948456577732901557676270787330537784710070419977044195075815826751082458163068103760536877518426628443250480300984216173224289663858805001721799917752916563452969563353359768746837901018067371067116548361 (-39596714500377409952343741/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1096428802870075182275514214310762135335865251589998737275518451480205590187088742309662628194035665275259710740783967533853189223891731604561708880782570946109998351792249826122969401118470917431059304013843375388427002723429544771115724913643785 (-197447409465427662346407777/51878500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2768059570308623712715531775714416686059860169461826340355902040278131874259962780743866318394485266467875727118884818487656440206756590182051996896771203208272285220029373020020766919585779555951099623532651174038082811281839149201245479531041029 (-24908079972784366334084943/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923715027745220285103634314360642800725007925650199781290447435900959240991377521878908399405705097334380631686126123005969620704374336026757176849359122174471017827392626335663666807212515541008642686628085679316662227023046119641043828643971333 (-3987447035441545193246523/1037570000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1530258130844347950802771424362953660091555082147022867904059334246666778300606059061894978238164618053184300382792500124757741510320780127666100831524899820845391108712649895359619576700165141649666699780490140904891536246882312882580751882506503 (-9963655327987574852053341/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1113411532363473119050751500562390954921693598686859361268882107903163963722146622756678347644735576738660680787178658386783099158498036517604335515972813565883577704051635609154756199908537461584262636616966215309988460214818163968407103278575879 (-198573475259992368822276351/51878500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3073184368374538374910420672319718665197051613902504375595160915873905070196149852800599424312740893404910094127396126594556426271767082985352573941352669747512540929104114109786662965344423027484379261330769518789410465021903362203395845736222978 (-39496438964916373361277171/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2746730024719066737142398436226435971693391734792036199280957583840284997531810700030197569859358685783175072074835710622113815984366209796459957586886347113239769286767754361096847491710829429158282200310066998413550502643339512162914665197588738 (-39763532402847508933891881/10375700000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2162803196968971962629876869486865394746138515353346459998670029775605954288968034699685587339012832030437344486093328145426800839508590771815115602828225110644556551467094166915163402741068858168661414522210825942903296835101623392856618883207424 (-1594965205714037806884363/415028000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428764063436651759960060874353916843600552819323710205195130895320086108133498512272756864725172648809872703477302953892016991633652067916787923829510738204611706264654321505133199144924953347836404425992410515812957720811624724363959141780504705 (-39308948184620625290424483/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494017837058685354129349831775477403399871899624186684153994731829011228896291810394127058456330468606381003583543559793832545245314471972777494029271236718108623144091136485624702302286933922814666390439701323224311348069813680918256004681814279 (-198711109180366501253627073/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1727185616920912811912730979060893052006826758726405459921442268116449051616780378377429944204262357390430375038694944742089199246511781610004302953062727130768529957204623111172377264235040730032915716325288333717611142537560752657581285277815043 (-1252090375511308139477763/334700000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3294972895090810783597818077204317099188996183501505185745483711843217050407108971660677241708730924091528891012391999674475716575630210111384148628425048976329769331947124015479836162907066918697178747460805050641513313532594341881699732403138691 (-196881070377273110593340793/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2789200041223305041662127975768608463304599483017642996084343340973895884030689079562791095847294241049923684137396142082389012561619779257379910868921213878229360307129046634442618314818568567032144383252842547777218657131555432497331027667378307 (-39865788549956720162393733/10375700000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3300007245987635267203318205187962503227265104346004375560063946969820687248974331281692153708391350241400395560850954020766518160936461521799647311782546249949422728103191078801695091710608695366906908315803197010670154905293069171776213355614468 (-19718188799589299524291773/5187850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800331197347879509542292300564291643899246398892629276964411504078324520212693037255909031884259603161617334596800382140525210180143525872926663384976316561671475564012726817929696552752763816618005260047898280369741752791777194209582973341405444 (-198636035403768062436252381/51878500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2128696667801831344768495672666185760930610535994594689932359954208140881209992612856586736215340885163456201144489554410564996348689874221007442882230151254457177824565473651736982457035590207832529107463662831381831415883970568515783637805371652 (-199370558344799535831752739/51878500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2554066629684604083537757062008628440803217067304789145534582444383070265371802835556326569252680859258865575458825395596005273351064499971724402940065114234095645827441341010358480471948366624394286286360737155040767782772506530365584476668965124 (-39599547378426920945399073/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2028018010930317546799030558143207078890531876281052090447689766962521506491382913513339694805164350494274101014013993464282558605074655068166319112818281143212587675941494641199218152976874856704970896009412296237240913627304091066700773442146564 (-198754079696824969821632013/51878500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1796971336877962415848087706146816929733471037005085357452545647735461865630832767472004629594141724042868548889268831576361300768823214040518658890107042198926785587967097008854065884989131191269685957758402531327296161623001663679602599017996550 (-99473842136645820197417733/25939250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2124747249737712627368870071340942670740499206554197812940758725632108291818049702689023004184820364339698396245290247639246944634451025938621556236368509008427451497076780578199434541540363107426247152951129366194961691389831685480316831844618502 (-198803885517467034716822889/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563412670716538607986947707176454211169972804736826050070662711270007111263850336979336178634266295203369542669625617035694298698169999511466250326102173798822367592721620673914438459967850314485129343126007457959527466757297590984372443667398918 (-49682973088696130388480717/12969625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2074368603459040210923451606095397122223789297530636580476947898910881130684830580709802342824832394511735167371278311077322542659112930900922676727603177514852088365378044216097504840771038300204456516522422223432971439229152564004362648901525766 (-198350865422745014382516981/51878500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2464125455616811378865459687833658154220086590001594861081998470861242764134797102564890491027408567141500968877670228427325007899596892374489547524739486960786398153340023326431077171627205834605494993720275659684238105267372358390397253083000963 (-159183780305754698911083/41502800000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2773500461710403185664252830907760367516089810778537326136874351551710416212818253776876702787239516356521446030423214965159443799088537943181850289153253887082744873678383383873792709292076684485065192068304616859468355212285837131227633210269825 (-39060059304930328069187253/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926763143842850670947124578486788010019476680089255120071946888745775087734317853537555645850431887152627794046242544773422796376334838785351379073020353903468033429304965463156025645065577804574551080479176147003147248382450550839611513458295049 (-6404163647331135556236681/1673500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2257041593775578787896186895231059479077033322052443592603177666695859309603175148229690309570155201694787935436394472219813637384593680889097560475471326988553510860485885868995027460415565944437607992296148765074482951355811519059197050489069699 (-24618403158404732594741013/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574525620036080004536712563797966103276877223604044500773918203920933206221256870739973841678275311297568921226955018730677968192152856272065928469534734993108155628563954463505645419354893931440847823787308770781233105505881746355403246693949705 (-99096266083195444520030217/25939250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2650887189033411365128637367618462984350884424277666878726567458327019933847930377184860411509453624867282827520120208734135203648852823724103050637303202085488285121344049436115229452380106001169555729000497774325096397544218417184594208506081541 (-99564325737450559286883261/25939250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1904887211773768075260752077200278713662343613703931147664386261493898305676658644382147347323169016530755049060359658254421423209755240184644603136772638792492643850024495351875727468846488403777637954442582230582590538394291945586140431432098055 (-99362997515297520888382167/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1439137395442152209397292854820375212774803021556527107899234500389332506124656594935146784702687084866024596961424256247988606015998170770658711761911891994980950670514233348912275504947417075418064788136240909768308784579511218654840370832253191 (-39693237264820750726054821/10375700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1335730166227159367964794390772565493456453190300459274836198449679314872142842054340664045124065530704450095132412869725746821394218158679058102556884072900174533467368218685099299445368234472017678879291887376458277444288334075415067080541458690 (-3973998954679209577106727/1037570000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (10041/3200:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤278) (j : Fin n) :
    Fin 278 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough128 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough278 : ∀ j : Fin 22,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 22,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h278 : j.val<278
  · let offset : Fin 22 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough278 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3305840716739150013018091836033461439429546373756163071589915117101867484059557956145902656851461933468185442704576047537615024885979760750873932289549555773769631490489629962845359776506602477233542477839588911453635467757373024541684761484152963 (-158024353694225442561/41502800000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3304420325477221606047162576413668267480962739560784526858658001955554902474217141661979989183754048049079804757110128296434469999433955734802801584527570884670904298562480312559731645826957612749705492994027659400727255889759496802250803203166339 (-39489114326624970660126267/10375700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291641049769675635454885823495893593178070939530401630427382218413525174267500694491769071797259398222866203791255450575794103856403497166655418598219729336934660850602659361248695377955846087429910813458462304602624773056152262073399294363639939 (-196681986334092602434722297/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662513809886666961842695793250377492931429606744171381108386954246761388468752298310681568894885526158606705818743288301208949379938528927083085334371332207556730261326022740595077502712040679088144165969476418101717513882849320375021128789967111 (-197302158098775511797534519/51878500000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2696716400136732171555080611777975766568348907158955474515759781001001468896825479387722303745214430610164812149708566513643416553071248738741143325541547515465351097369919462585292115164644269749949077051935491254895247761454895373663754850783496 (-19900809439337323311222789/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2055037274257111893113780738575561416471108693195417879539491228887533558884010796814756896245031517943479187327224561596531104626808339631102729590763627782214808154017977336936729364770847351892695357452746590789445226070526132812058163734761737 (-197451930380114582692866393/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1465879441278285301082588740752547626430955175770914535222353322893433687233977418376749511237929278787514152382480549757052202065858820874483249627471830416727417787815720063297401102544018519115756090912999956774211232355800409174029357570199817 (-49297759167014433572574381/12969625000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2165708601929580082557542215329703726955558221643922540363830752902508277841774478923887335476078743110520480045407984169137915631716277028140308340186079594516301239380036775641450298574458525775388962430887444458900647447132936219656045570515208 (-199348836749335936672110639/51878500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1661238381147240481511823393530626190611702948456577732901557676270787330537784710070419977044195075815826751082458163068103760536877518426628443250480300984216173224289663858805001721799917752916563452969563353359768746837901018067371067116548361 (-39596714500377409952343741/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1096428802870075182275514214310762135335865251589998737275518451480205590187088742309662628194035665275259710740783967533853189223891731604561708880782570946109998351792249826122969401118470917431059304013843375388427002723429544771115724913643785 (-197447409465427662346407777/51878500000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 278 16 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2768059570308623712715531775714416686059860169461826340355902040278131874259962780743866318394485266467875727118884818487656440206756590182051996896771203208272285220029373020020766919585779555951099623532651174038082811281839149201245479531041029 (-24908079972784366334084943/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1923715027745220285103634314360642800725007925650199781290447435900959240991377521878908399405705097334380631686126123005969620704374336026757176849359122174471017827392626335663666807212515541008642686628085679316662227023046119641043828643971333 (-3987447035441545193246523/1037570000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1530258130844347950802771424362953660091555082147022867904059334246666778300606059061894978238164618053184300382792500124757741510320780127666100831524899820845391108712649895359619576700165141649666699780490140904891536246882312882580751882506503 (-9963655327987574852053341/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1113411532363473119050751500562390954921693598686859361268882107903163963722146622756678347644735576738660680787178658386783099158498036517604335515972813565883577704051635609154756199908537461584262636616966215309988460214818163968407103278575879 (-198573475259992368822276351/51878500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 true packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 278 16 4 :=
  .split 1 false packedTree0_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 278 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3073184368374538374910420672319718665197051613902504375595160915873905070196149852800599424312740893404910094127396126594556426271767082985352573941352669747512540929104114109786662965344423027484379261330769518789410465021903362203395845736222978 (-39496438964916373361277171/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2746730024719066737142398436226435971693391734792036199280957583840284997531810700030197569859358685783175072074835710622113815984366209796459957586886347113239769286767754361096847491710829429158282200310066998413550502643339512162914665197588738 (-39763532402847508933891881/10375700000000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 278 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2162803196968971962629876869486865394746138515353346459998670029775605954288968034699685587339012832030437344486093328145426800839508590771815115602828225110644556551467094166915163402741068858168661414522210825942903296835101623392856618883207424 (-1594965205714037806884363/415028000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2428764063436651759960060874353916843600552819323710205195130895320086108133498512272756864725172648809872703477302953892016991633652067916787923829510738204611706264654321505133199144924953347836404425992410515812957720811624724363959141780504705 (-39308948184620625290424483/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494017837058685354129349831775477403399871899624186684153994731829011228896291810394127058456330468606381003583543559793832545245314471972777494029271236718108623144091136485624702302286933922814666390439701323224311348069813680918256004681814279 (-198711109180366501253627073/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1727185616920912811912730979060893052006826758726405459921442268116449051616780378377429944204262357390430375038694944742089199246511781610004302953062727130768529957204623111172377264235040730032915716325288333717611142537560752657581285277815043 (-1252090375511308139477763/334700000000000000000000:ℚ) true)))

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 278 16 4 :=
  .split 1 false packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 278 16 4 :=
  .split 2 true packedTree6_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree9OK_packet0⟩

private def packedTree11 : ClippedChartTree 278 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3294972895090810783597818077204317099188996183501505185745483711843217050407108971660677241708730924091528891012391999674475716575630210111384148628425048976329769331947124015479836162907066918697178747460805050641513313532594341881699732403138691 (-196881070377273110593340793/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2789200041223305041662127975768608463304599483017642996084343340973895884030689079562791095847294241049923684137396142082389012561619779257379910868921213878229360307129046634442618314818568567032144383252842547777218657131555432497331027667378307 (-39865788549956720162393733/10375700000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 278 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3300007245987635267203318205187962503227265104346004375560063946969820687248974331281692153708391350241400395560850954020766518160936461521799647311782546249949422728103191078801695091710608695366906908315803197010670154905293069171776213355614468 (-19718188799589299524291773/5187850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2800331197347879509542292300564291643899246398892629276964411504078324520212693037255909031884259603161617334596800382140525210180143525872926663384976316561671475564012726817929696552752763816618005260047898280369741752791777194209582973341405444 (-198636035403768062436252381/51878500000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 278 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2128696667801831344768495672666185760930610535994594689932359954208140881209992612856586736215340885163456201144489554410564996348689874221007442882230151254457177824565473651736982457035590207832529107463662831381831415883970568515783637805371652 (-199370558344799535831752739/51878500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2554066629684604083537757062008628440803217067304789145534582444383070265371802835556326569252680859258865575458825395596005273351064499971724402940065114234095645827441341010358480471948366624394286286360737155040767782772506530365584476668965124 (-39599547378426920945399073/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2028018010930317546799030558143207078890531876281052090447689766962521506491382913513339694805164350494274101014013993464282558605074655068166319112818281143212587675941494641199218152976874856704970896009412296237240913627304091066700773442146564 (-198754079696824969821632013/51878500000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 278 16 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 278 16 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1796971336877962415848087706146816929733471037005085357452545647735461865630832767472004629594141724042868548889268831576361300768823214040518658890107042198926785587967097008854065884989131191269685957758402531327296161623001663679602599017996550 (-99473842136645820197417733/25939250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2124747249737712627368870071340942670740499206554197812940758725632108291818049702689023004184820364339698396245290247639246944634451025938621556236368509008427451497076780578199434541540363107426247152951129366194961691389831685480316831844618502 (-198803885517467034716822889/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563412670716538607986947707176454211169972804736826050070662711270007111263850336979336178634266295203369542669625617035694298698169999511466250326102173798822367592721620673914438459967850314485129343126007457959527466757297590984372443667398918 (-49682973088696130388480717/12969625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2074368603459040210923451606095397122223789297530636580476947898910881130684830580709802342824832394511735167371278311077322542659112930900922676727603177514852088365378044216097504840771038300204456516522422223432971439229152564004362648901525766 (-198350865422745014382516981/51878500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 278 16 4 :=
  .split 0 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 278 16 4 :=
  .split 1 false packedTree11 packedTree16

private theorem packedTree17OK : packedTree17.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 278 16 4 :=
  .leaf (decodeClippedLeaf 16 2464125455616811378865459687833658154220086590001594861081998470861242764134797102564890491027408567141500968877670228427325007899596892374489547524739486960786398153340023326431077171627205834605494993720275659684238105267372358390397253083000963 (-159183780305754698911083/41502800000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 278 16 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2773500461710403185664252830907760367516089810778537326136874351551710416212818253776876702787239516356521446030423214965159443799088537943181850289153253887082744873678383383873792709292076684485065192068304616859468355212285837131227633210269825 (-39060059304930328069187253/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1926763143842850670947124578486788010019476680089255120071946888745775087734317853537555645850431887152627794046242544773422796376334838785351379073020353903468033429304965463156025645065577804574551080479176147003147248382450550839611513458295049 (-6404163647331135556236681/1673500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2257041593775578787896186895231059479077033322052443592603177666695859309603175148229690309570155201694787935436394472219813637384593680889097560475471326988553510860485885868995027460415565944437607992296148765074482951355811519059197050489069699 (-24618403158404732594741013/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574525620036080004536712563797966103276877223604044500773918203920933206221256870739973841678275311297568921226955018730677968192152856272065928469534734993108155628563954463505645419354893931440847823787308770781233105505881746355403246693949705 (-99096266083195444520030217/25939250000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 278 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2650887189033411365128637367618462984350884424277666878726567458327019933847930377184860411509453624867282827520120208734135203648852823724103050637303202085488285121344049436115229452380106001169555729000497774325096397544218417184594208506081541 (-99564325737450559286883261/25939250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1904887211773768075260752077200278713662343613703931147664386261493898305676658644382147347323169016530755049060359658254421423209755240184644603136772638792492643850024495351875727468846488403777637954442582230582590538394291945586140431432098055 (-99362997515297520888382167/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1439137395442152209397292854820375212774803021556527107899234500389332506124656594935146784702687084866024596961424256247988606015998170770658711761911891994980950670514233348912275504947417075418064788136240909768308784579511218654840370832253191 (-39693237264820750726054821/10375700000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 278 16 4 :=
  .split 0 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 278 16 4 :=
  .leaf (decodeClippedLeaf 16 1335730166227159367964794390772565493456453190300459274836198449679314872142842054340664045124065530704450095132412869725746821394218158679058102556884072900174533467368218685099299445368234472017678879291887376458277444288334075415067080541458690 (-3973998954679209577106727/1037570000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 278 16 4 :=
  .split 2 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 278 16 4 :=
  .split 1 false packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 278 16 4 :=
  .split 2 true packedTree17 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 278 16 4 :=
  .split 1 true packedTree10_packet0 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree25OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  rw [show tree_packet0=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S7CompactSplitPartTbjcGrouped4Support16 (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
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

private def supportWords_packet1 : Array ℕ := #[499359660726913885402729010396741407239157612404990665978368262185031461392875274180631303374913144906693927215863784429409392654051304907208540075649441016528934203568896751164963607211756074436843727852091428291572311309081245496141549868158182973586881688638400099635100778217961528118279174623166238411564570620207173832055708003922998705534802930909204512294299290308728750132370117964859637260780157077955729,
  829973609745521917670871687886504683343842015778930412641543004073260514150228158263835411224550621226575497323328198068992648811272348441548552500406103355162098929720472099727302645208773861700382875269467653382069487977371861217056232334247690900769728943539416459397065704759394615759543543029854881852244253894637322578039992317638309344740128348027851070964014958993128399915780525906765386099499043813530613,
  709672448517408847741904904605912511937551622725302678612053493694935361812958640180281321176876002107006478464265899327893326669498494425232142298919979640126617592001852838075776374187465234900264398637069300386629116104979490069705149267711523879549504787417789340484115113192262056855700540540504958846014453376917308435902826768260487972637922918221102201778088942607205468735683891413537364848606748233060194,
  864135021346713417318326326754991021178396969762537618262304622661117952249216528777760182139961022915864187542313537157776876899614894898299963976447014941649449267127886634306993494587337962775154902504962494645944305667888637483096601856509122826276647307587353977051811625803786796897373583490489411944419184899525465937748397256833114478780630161204172012466073121664029415677608050525920423680100853389604240,
  765725847902164884939943804383053613658881711245659918578230655105818700468617054390830503066436289575262175673196498409516077431010008535664049572951403112601409068777694670358442206477640068641557248296862612388254705688900639989643199037122008591338249350365038360782199915981643206340380996490904791561902814173750350188625288066271481257160639009926952462465577938601657289117085065477207278716091051525594921,
  1080209425290205964314641666810534687982615153811288020137044099817754458524768687758330473807524192402802840712480113881189255774526629262277490934087164327536587696781969787367263547101521784500870040935035867303343454996403391152695483509562495034637448309439273426339995988238006718562939316062388107263673072574615511550979788202478489351885176330999662703785769077026630393672638645324207181806746190170297562,
  365038692828934393715191645329180748356795214154906284080488055568128173741035566412967776956733405424724698117740466249300775624281003329305276846370974694447589731534633097039386513979115895399808004997462455792723886928388466912965936561811476256986791561287001717779506535920477385758358577901062016147925391922078603495844605795320724011898591355871008301165225342561025059757458960373582787059037582499216522,
  65245213138811914740874610557563529342910465814081477834747702785691939993838644133618692728090704585879145883803234091645469751891940444919766397390811675244182309363041467114332960889862046695330330178499116804407285750590473013270]

private def model_packet1 : ClippedChartReplay 64 121 12 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7670124964043/10000000000000:ℚ),(187761/625000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(20192577/50000000:ℚ),(187761/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(1316341/5000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(18024137/50000000:ℚ),(50728549/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6304362786729/10000000000000:ℚ),(50728549/100000000:ℚ),(1316341/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5218056111729/10000000000000:ℚ),(45769729/100000000:ℚ),(45769729/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 121 12 4 :=
  .split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2818056186244768437714787622363980035026178284604858457764419520550157740119172561483658954437656385960211361882478374136022914084448777138348277433592997169259258508224284809236294347084605233983973333655958920313150510676371850765443000636920064 (-39506331121370848707233733/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758618130716430530389624032760178471641224280360431224109152903314693604704745882736903095758001546783705188890388751898650968030882202544582286259001884246821727438609496751425267110511052374097510413425936063363528850778600769559144523413758081 (-981801890742680478631707/259392500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2361895860263300912637164828679942368859132662960164818759936884883586366799576156680094634055922061391114918016682780772682648228117558826505668770600909179536960005765810164532676807251018769337500094272635405544365110338769930875312880722235652 (-9899601737286322301888409/2593925000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1940358860614453580660442951223483655697292988252535492868259809873969342232741129976738326736228213229394726677552992278408008425639659919255057356042161002772533693903956093781932319963836641217051416617069310342658408829965911444792393572667654 (-199374195970009502799079611/51878500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2165951020719919538153975461213103533102053972425382346826814050742146049544170890591976530045164852665483967755887663542650019090537448384852713659620610946103784841366654561658666622989818181087322720690248824891123927268512989519391750141313153 (-98685109698505487717069949/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 485906469319781933161016426979999124547491541309998733871681815162932769155110470750772127053480390558123244521729159812939648562892168462723950492137391057631279460747799009331719159665063728626642980300381491623641541651540799027956477706600711 (-39454036930009751352471057/10375700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2130442619659059009323255288558818290855893706407646484170707486807645406041015680307554474895985274462181611640535526415158032620039626712299138784945297846759976123957230094771166365277698762091648015616551167887322752446754395988238737007734913 (-989756293850448000525099/259392500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2202914038710539898643591917211020599239744194748497884768694721989630588814961522932528520183108520085811408888857320185727023547203348744837086563517527161109113316325537712485974420502204385672901750635430842352631207173126409553390811878203521 (-39801027765499187245585233/10375700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1976135805537825396784902262050202803419007208811177296137370803121621932733647167052207641177615097936383205501359858851122349986845418917897527977208631804775843398763193041341492231011216022401902788719336385929938446625783348399328424361648390 (-3960690536675882478123/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838943726758214956916956445364934381840759194281601694781209755550734547397670191261119255305066449602418797198586464201952976161303899909299716773661420498176996424504574739851258583033808225043101567195916727404073091593730705422570144080072967 (-99184160873964441831462303/25939250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366507168250057601909805369997544971495506080800589148557357480501308131617410679289734374110828949358619627677571803662842056656555412450897541789136352590539386891687000749488991657317734154292305174213115930465374379515858628427614251846082689 (-38827403519769116928778119/10375700000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2075146364830000467307901779388373148661723194848950074875471121632645110459298418076937522896079106181219512883446434367584692243280482148737571732746924597654605921276435526825312675783530187927511225338028167228544446988790050491517971501355137 (-39874424018670156409895517/10375700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1192306228880601112158405244810667445127024225411854308593632252410741098698407210035733965804841151484289070789978143182680882185940090234285443842573538245360549792354441782761115317410650624839123629923221830360482493350418070627307177564135686 (-199306405944988310394607209/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1041663827300342361932447927361916426671776898635760608924628529536125335342824623510074852382248763578661851822310846185202572479417743976399254559684850105468248891561736206427775720012190025146669057455855528829835036207083387915380850369499399 (-49691419152818010545008083/12969625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1374681711146935244363346165620792550771732058891064290646906633365983472258900991179420515308990016249993535853119821542523531777550665952415447301959063971696395445617198263740479747478093478257505165183224221042953613860246493814292027094442113 (-19416300907989453060617193/5187850000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2399645183018373391660056995040256885395949256706006190437839728898927581767398721656617531665970492884838968753378619036847823179080867167748534124014729150103218330933236170653226525586597598297164680946074747180781693736151902061625742767239424 (-199365408602962893677860113/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1930095692431133223301162139216695370470863496444791830813747039886873132208591325722039560839720920110430454638169386885815369698252786062274210089655575817510548348137045828123951262613932948559738503251224120065969157378007597501339625668546689 (-123549444606494390739/32424062500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070474378842513231478066333090834921504178527175349416150704051226780764987895947988908313105645791032185390088532386773000435696757857820412489897393439639942333259033260981951129603289013095383947906393710247569928396052968786663027451641790593 (-195519414969742451571574851/51878500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2074095527430468777340189216857008051292329065010935393395669575173175088439906348624969566478177940716071779395659562030869456444412812101334519480780075498426293123711880691858493845314818848264217224051278825023724494017371319172668997525897478 (-24793494342915956602077501/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1769645344887255604942701315454047685422480103732109321858186895014493072493394793208491753791786810206680422110701910606282219701387035734855087183276785087576072357185370055247437465762401298026437662510715567044704141190242527728492148633719047 (-198160580522393190803684379/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 718915467088326214485691511334323249314650184732918730251028166824641333477637068127808287708681349379109945939956674937880024195501040846732078863089653519298367674692804947591322200451309858251525602628345487791098344153670456570795165122715912 (-199170011197660393771702911/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 352643622232471800632418326073985406148906104284296520643918905939347609684996752550623275344070825781877307912052111816374315760693935312873435747776639878980066499474078039928928052973579999372473166678993919846789399050772073835622465067143432 (-7879399432241684576953023/2075140000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (10041/3200:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤121) (j : Fin n) :
    Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough121 : ∀ j : Fin 25,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 25,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h121 : j.val<121
  · let offset : Fin 25 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough121 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 121 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2818056186244768437714787622363980035026178284604858457764419520550157740119172561483658954437656385960211361882478374136022914084448777138348277433592997169259258508224284809236294347084605233983973333655958920313150510676371850765443000636920064 (-39506331121370848707233733/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758618130716430530389624032760178471641224280360431224109152903314693604704745882736903095758001546783705188890388751898650968030882202544582286259001884246821727438609496751425267110511052374097510413425936063363528850778600769559144523413758081 (-981801890742680478631707/259392500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2361895860263300912637164828679942368859132662960164818759936884883586366799576156680094634055922061391114918016682780772682648228117558826505668770600909179536960005765810164532676807251018769337500094272635405544365110338769930875312880722235652 (-9899601737286322301888409/2593925000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 121 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1940358860614453580660442951223483655697292988252535492868259809873969342232741129976738326736228213229394726677552992278408008425639659919255057356042161002772533693903956093781932319963836641217051416617069310342658408829965911444792393572667654 (-199374195970009502799079611/51878500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2165951020719919538153975461213103533102053972425382346826814050742146049544170890591976530045164852665483967755887663542650019090537448384852713659620610946103784841366654561658666622989818181087322720690248824891123927268512989519391750141313153 (-98685109698505487717069949/25939250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 485906469319781933161016426979999124547491541309998733871681815162932769155110470750772127053480390558123244521729159812939648562892168462723950492137391057631279460747799009331719159665063728626642980300381491623641541651540799027956477706600711 (-39454036930009751352471057/10375700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2130442619659059009323255288558818290855893706407646484170707486807645406041015680307554474895985274462181611640535526415158032620039626712299138784945297846759976123957230094771166365277698762091648015616551167887322752446754395988238737007734913 (-989756293850448000525099/259392500000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 121 12 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 121 12 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2202914038710539898643591917211020599239744194748497884768694721989630588814961522932528520183108520085811408888857320185727023547203348744837086563517527161109113316325537712485974420502204385672901750635430842352631207173126409553390811878203521 (-39801027765499187245585233/10375700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1976135805537825396784902262050202803419007208811177296137370803121621932733647167052207641177615097936383205501359858851122349986845418917897527977208631804775843398763193041341492231011216022401902788719336385929938446625783348399328424361648390 (-3960690536675882478123/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838943726758214956916956445364934381840759194281601694781209755550734547397670191261119255305066449602418797198586464201952976161303899909299716773661420498176996424504574739851258583033808225043101567195916727404073091593730705422570144080072967 (-99184160873964441831462303/25939250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1366507168250057601909805369997544971495506080800589148557357480501308131617410679289734374110828949358619627677571803662842056656555412450897541789136352590539386891687000749488991657317734154292305174213115930465374379515858628427614251846082689 (-38827403519769116928778119/10375700000000000000000000:ℚ) true)))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 121 12 4 :=
  .split 1 true packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 121 12 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2075146364830000467307901779388373148661723194848950074875471121632645110459298418076937522896079106181219512883446434367584692243280482148737571732746924597654605921276435526825312675783530187927511225338028167228544446988790050491517971501355137 (-39874424018670156409895517/10375700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1192306228880601112158405244810667445127024225411854308593632252410741098698407210035733965804841151484289070789978143182680882185940090234285443842573538245360549792354441782761115317410650624839123629923221830360482493350418070627307177564135686 (-199306405944988310394607209/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1041663827300342361932447927361916426671776898635760608924628529536125335342824623510074852382248763578661851822310846185202572479417743976399254559684850105468248891561736206427775720012190025146669057455855528829835036207083387915380850369499399 (-49691419152818010545008083/12969625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1374681711146935244363346165620792550771732058891064290646906633365983472258900991179420515308990016249993535853119821542523531777550665952415447301959063971696395445617198263740479747478093478257505165183224221042953613860246493814292027094442113 (-19416300907989453060617193/5187850000000000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 121 12 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2399645183018373391660056995040256885395949256706006190437839728898927581767398721656617531665970492884838968753378619036847823179080867167748534124014729150103218330933236170653226525586597598297164680946074747180781693736151902061625742767239424 (-199365408602962893677860113/51878500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1930095692431133223301162139216695370470863496444791830813747039886873132208591325722039560839720920110430454638169386885815369698252786062274210089655575817510548348137045828123951262613932948559738503251224120065969157378007597501339625668546689 (-123549444606494390739/32424062500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2070474378842513231478066333090834921504178527175349416150704051226780764987895947988908313105645791032185390088532386773000435696757857820412489897393439639942333259033260981951129603289013095383947906393710247569928396052968786663027451641790593 (-195519414969742451571574851/51878500000000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 121 12 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2074095527430468777340189216857008051292329065010935393395669575173175088439906348624969566478177940716071779395659562030869456444412812101334519480780075498426293123711880691858493845314818848264217224051278825023724494017371319172668997525897478 (-24793494342915956602077501/6484812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1769645344887255604942701315454047685422480103732109321858186895014493072493394793208491753791786810206680422110701910606282219701387035734855087183276785087576072357185370055247437465762401298026437662510715567044704141190242527728492148633719047 (-198160580522393190803684379/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 718915467088326214485691511334323249314650184732918730251028166824641333477637068127808287708681349379109945939956674937880024195501040846732078863089653519298367674692804947591322200451309858251525602628345487791098344153670456570795165122715912 (-199170011197660393771702911/51878500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 352643622232471800632418326073985406148906104284296520643918905939347609684996752550623275344070825781877307912052111816374315760693935312873435747776639878980066499474078039928928052973579999372473166678993919846789399050772073835622465067143432 (-7879399432241684576953023/2075140000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 121 12 4 :=
  .split 0 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 121 12 4 :=
  .split 1 true packedTree5_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 121 12 4 :=
  .split 1 false packedTree4_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree9OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show tree_packet1=packedTree10_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree10OK_packet1

private theorem numeric310Signed330TailsG0S7CompactSplitPartTbjdlGrouped4Support16 (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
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
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S7CompactSplitPartTbjcGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S7CompactSplitPartTbjdlGrouped4Support16⟩

#print axioms solution
