-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S8Tbi_Tail330G0S8Tbjdk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:41:45.061403+00:00
-- url     : https://prove2.me/submissions/d7998666-bc4f-4612-9b1e-3e6f049e4415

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

private def gridExponents310SharedP12601D4000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229745385610, 10229745385613), (10461140498868, 10461140498871), (10694171920277, 10694171920280),
  (10928826538883, 10928826538886), (11165091540729, 11165091540732), (11402954397907, 11402954397910), (11642402858162, 11642402858165),
  (11883424935017, 11883424935020), (12126008898385, 12126008898388), (12370143265632, 12370143265635), (12615816793079, 12615816793082),
  (12863018467892, 12863018467895), (13111737500365, 13111737500368), (13361963316545, 13361963316548), (13613685551201, 13613685551204),
  (13866894041108, 13866894041111), (14121578818621, 14121578818624), (14377730105543, 14377730105546), (14635338307246, 14635338307249),
  (14894394007050, 14894394007053), (15154887960836, 15154887960839), (15416811091888, 15416811091891), (15680154485943, 15680154485946),
  (15944909386444, 15944909386447), (16211067189985, 16211067189988), (16478619441937, 16478619441940), (16747557832247, 16747557832250),
  (17017874191399, 17017874191402), (17289560486533, 17289560486536), (17562608817708, 17562608817711), (17837011414310, 17837011414313),
  (18112760631594, 18112760631597), (18389848947347, 18389848947350), (18668268958684, 18668268958687), (18948013378949, 18948013378952),
  (19229075034734, 19229075034737), (19511446863000, 19511446863003), (19795121908303, 19795121908306), (20080093320109, 20080093320112),
  (20366354350212, 20366354350215), (20653898350230, 20653898350233), (20942718769188, 20942718769191), (21232809151189, 21232809151192),
  (21524163133151, 21524163133154), (21816774442627, 21816774442630), (22110636895692, 22110636895695), (22405744394895, 22405744394898),
  (22702090927285, 22702090927288), (22999670562493, 22999670562496), (23298477450873, 23298477450876), (23598505821706, 23598505821709),
  (23899749981455, 23899749981458), (24202204312075, 24202204312078), (24505863269375, 24505863269378), (24810721381429, 24810721381432),
  (25116773247029, 25116773247032), (25424013534195, 25424013534198), (25732436978715, 25732436978718), (26042038382740, 26042038382743),
  (26352812613409, 26352812613412), (26664754601520, 26664754601523), (26977859340237, 26977859340240), (27292121883833, 27292121883836),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP12601D4000N64[i.val]!⟩

private theorem supportGridValid310SharedP12601D4000N64 : supportGrid310SharedP12601D4000N64.Valid (12601/8601:ℚ) (12601/8601:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[991143889904495528720805171206082772262129799269532993165205161180827279804369406605853286738931116869088928719337113846304678637211793897750475791116757610414645839956680452898062061684967172259524984220305366082251345797347666010024505414238868599425306895465822502850213730239358709899819033315054908577462705298347048987972445731278461463484077336829089267506049728610146054211081659212189686364034683492398326,
  573759644990480779609472201023291582841226810591841450423128996073923366161507065551869324128543100216888846489469060891896968380826521916667712847661692133302061425787050531014416907185460885255960451818312823201900337735945034046963988227063398792968699115502549393373716083608801137223088348277168901587381081677467430659397261851454828477891926086115579184000925828552536054575174481710292916116045749657131921,
  1031653402027441563518933528994698752401113057421509645601760505501264056238215151381515624217328352292685203278344995803446231400939408112978805701432747377692369205829518108502510824386405879500220017192803448240494109822671272512903645133909328512208291899805813663947402216449212501834588676359708053254498366746205435807425202197022253543362285497526853826405081499613167007163496445788615508930609595108913773,
  942786849908833804059208710999440710215330340947965645396803742255307102053160041713072253489758839029406019097572506323746460193418874823135462558285539564799705841451787943444553181973179452311621633547779438836664619936611685652560193406251982237493343400680365424543547790644880194931977559157729038488710830325444370000417895621121661278175967686140771550971221123534823187244768471589635577975288129104974425,
  848430682872768233358067898150874284156398294654701242000207946859445246073014266450507794444265713496916838139819409238018864650765122328192407782192223223659778144735508123524046629132987032595353886156627988493398831501221993570617782679421930248532338485989449151988332361545157130371604969421088810608808199281634905653749971793148811865282985072033910604209829728125137790607124878009693158352473324453838936,
  562387246892442360201475876532745411389622921496297737440476155749346149897469016921890405353412141026814246598916880911746611171805954661616624835562798689390132613774335930150551896804131397574308547100674535147280547478338872716124231347547411687855699700801156765968677657158780991376725147491722599381803610544914763685380759807149486247753315972645025384642341800915909902036297962643713189539267281774538106,
  928540462851768656091224997094853965463984381654187637573537712513996346857462221537573436034867392361532096772130306988103109252257141239310762409658103272566448254481197402099085109219012704895588866838755994472583714259806874637433650487534244108961525722329859505394287062264252066078011268100201396189696237411997256352544718962076717407130112906135627632238118701132554885221294832754780577090336144161671354,
  1008945701046649377529490008562734360112638979052827180738971757532553630575737092897695932218704998914638656080277728222314732009100288274607610098749139411676076395150026403468737172651796226195519287881087860640278930624193645069527568327108841939282864802085228271515623998397694152117687962054246877285520191050510072405768135544827759176613860017223687002212040489089602285159766891874885511267082122582221491,
  997472981167087002321453844070754982581603472496792735639061810025902881862069446710185451986219835860258156638988193770473429106506589004304376143398595529464364767310496354435646906800109522838954247752221653975241296124281444446819119692726747173525592831188444707814067262372864744459933702358233884518061724095841886454786289281480273688205638455853637094555061421718752297834014175660872420442705428891812832,
  817326012782095810657926731550859745199624776515395463553844744345697979446590362998801251607844850934771829142776677559360591318170824642432820249506079781747272419626283168829723149768446879446722453901943826567775173046577486610892669290819480173736566230887059797957374711755341621590020047774366203660736611753069087208932780800855555173637230579609726494024730499709894025866125649431178197119894654358063321,
  414051321109540449001259446581622358355688175436693182602373822455967175251333879092706810641991566485932338110426091869583208998981513700409993850527736742051711807418210515918457567526442456861384557946142096617905151031895608916781603810927366268390599927205024016193928314539802615204787967023357923852280918458143357121661670762383170623402009523268940991182783648159918252552965974774294959656806663463113247,
  68979021316093003727797772287922734154439337617006954817593075277029098020336642417860985435003228420021892282455575996136832822374683604889861725396071741938961366267871088649288288889003807993624878746741716842990281992737867375804]

private def model_packet0 : ClippedChartReplay 64 185 15 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N64 (by decide) (12601/8601:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8757113833521/10000000000000:ℚ),(15896301/50000000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895820875177/1250000000000:ℚ),(52999893/100000000:ℚ),(2778723/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7673370533521/10000000000000:ℚ),(14984243/50000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(26259429/100000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(50688297/100000000:ℚ),(26259429/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1304092626111/2500000000000:ℚ),(4573031/10000000:ℚ),(4573031/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(24665563/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028366440117/1250000000000:ℚ),(5299531/12500000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(31215623031/39062500000:ℚ),(8429767/20000000:ℚ),(5715779/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3344518742832520436491760969420040445266732843636864758870807313004846976833856501825356549920472987260351925101578590077721909130069956897620007234239090517525003997822833685457168039312512081580605644306390238358532142767702799742734080329318656 (-187722737167478561474383149/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257798740674437415875638776993371212728348341958343726779115627143229171126506061814729068758443358377447918033706747658623401144822106990917109881615667511958326581020307116091972692257161226441343522112804260302735659501547481390284458658562304 (-117027380165699152382343/31188790000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346282562884674578213515599850114901943524179130649515346821308390747286777576459864830838167303273147352798956552477154881818400984828267088723774600375515518687964259289820006172189254939428635749430038599940206130069954935276027017025289650435 (-120205915703847292393527/31188790000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314443887938790694284324488824794460256350018207975159586105607378659628283554805506583024533743404606557416733103053709426329969893471871582658403840461915039618636600826859418446369460229107525019288654316122748209569391550594127346145301782657 (-186034682170423616484657501/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1280347487679787545680839747804433036594109064128219076633280146883510410993187195032387655089871692724604265994129001482942805144071224432887364845915473527539665402825196011988925192464037467955414085068788785928283847673594944032746035454886148 (-187357068756677937175820889/48732484375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2913723022815100052728767187229846563933961566365727151274129498481755827463027694738063776571727163906993757455852508082544981927387586227492152646000917007790311207129148096005636922651066222284790685918133700974572386042424136034787165314941184 (-119792039893438808761701/31188790000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346749688552015654833357053698895662999355029030466334484828909452623130142482014301623214194226196504442104972499607455242386178191175922437313958757839223934983517970486924807667664660998228038361573781418184512094543113801997471351837211918597 (-75139182769479601879066473/19492993750000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3078406387411944731555957276225776400417901267452167651362129643657318924529699707635413341091229304499197644549482707265958863977881906239144401256691798228204685472889150718506379543115074630241716418497488710576471002288480599319654847505715462 (-297226668184219974483118629/77971975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2736459797817343485916264407531756058371691366586014922320735603152636983823431507837627652929657499746701583506604522418680357326902887947910358502729005374602908501932054418245462153060981809162918724728760879165532507734328303532169960616878209 (-2952675592795513271780477133/779719750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1907831765272237842931822109873091191600086010302983329782580329033486100194244860714444950742909430609870233051163717049564710669171166050867859117610814422037995533133317002013469031323408901590495736410487070964371332085264064621485268494205192 (-2996221578740170309274851683/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592515896929059074109876788153356420649899483228532176797757923565051257026788897539873871132021332571174248120830857214613601094667182939291805968969194530341903331501818148274584181734932944611445999500660271477254444393932405732832639661658377 (-5983597258397731398843650259/1559439500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303031581236916907354701744571174487648835704304326344406523839109350509427975214986246008734301671575560939585257621675320867190585413269324329396436275805106208855325904763328500750113968841788840123443838844543085654634972228579073435216654597 (-5932612183554128525137611957/1559439500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3256166301344156310451370143969619302404586317700645524143645216840489335118133288956447167839824538907628450274076073683822762591831253234033984725271883196903538835684049859367365971772002012908298904655534509672268116856087878101584097009741953 (-45690913681421554655923341/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2943824966517463815036796446988597163471054163918939340402323803971572708776626828817795384140995233540955603009710711427365311126101631421301657280450316192655011317857184776681817800331745365245068907597371882291491453055649764114139373737623681 (-187822035307772883074222463/48732484375000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2511256909101328730032946705776795072907351527724761703120502661772842515523785378505174236590727587751468383250633765297213888557240475976827854543163669272477397060558131272123840629418506929826394662739553049749315343165908537332189876893188352 (-186667466213301819965894001/48732484375000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3320995576776135085577383481870699380827037235453032308555268743528250472989694579101279396856117519052987815863910992082089723436285253377864293421733032833625449637100948914574425191802594384827415345636825102375938414052973617993293002181923072 (-186402424314372657515235783/48732484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2843076946667689406663199764018497295681378530161453788423060972539803594963764794696154440771588002274834209035635252586044712152725912084130895813389122721127245499903649306550175626570085610290562098458154780905459641333346887858834462457340034 (-187813935330633571118005419/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2379875457914414139280404272320048399436412493084792335044084331198738785881890391205696886661466046098809690726278304006633216128665506147644947267408240299505336975048257674196133332924276592936591842208719968767718590901123501547249027301933326 (-373591418893303712814027213/97464968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3330695089364425080303257972512664509588233496166973082091842589896982846329316446983787701262114492895693009607888260606712665955383552838608843916174548783573792949936541047363642143128475990679598385549152717991525180226973293225340749373034752 (-373893683210157672104656713/97464968750000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3318479260876458456293294216424279961072333585706571909970140221863280912462553238404904384688451240180575384260071345646454819888123452940928968047308257850566185152109484605876295314128704688927893249910906029442379494659003814687189973309518085 (-5960357937745014168998080359/1559439500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3008812815667673454560363880562247678629629942848013157695738693370467621819390417086531044190635567022569071762223304287668342628648414184200748042176828653067649196251478043696034790502418770130237131565227571480276824639303598010835563133743370 (-5977351359599502896396437653/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943623270430250290742764668761866179748895528578848125529953088515755843916874005479874189440820967167054468099190719564907309102219703875007778900841462870257440539236045966114317290603140839283157203307227133442548383460886817252571703543374091 (-5994474646727072315696556417/1559439500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254568634667266341335135834480029893839644130183183748408096676154247349673805136390318196587367381593334510306610541672925124939184684129280937297993248522087679367703399486536454848356401315277195851986095966506560505919118074445218482273931525 (-5845567461597221912819616933/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343507574909478859557662806685290149316555196150183493855482030449593659796854040274673392271537296525946215564014207613624938400319010331368213718760971079558645132848483573494195724949849434538150155900047837874766700932149317841562045085860101 (-3002655774670598077016485959/779719750000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (100609/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤185) (j : Fin n) :
    Fin 185 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough185 : ∀ j : Fin 25,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 25,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP12601D4000N64 (12601/8601:ℚ) := by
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
  by_cases h185 : j.val<185
  · let offset : Fin 25 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough185 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 185 15 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3344518742832520436491760969420040445266732843636864758870807313004846976833856501825356549920472987260351925101578590077721909130069956897620007234239090517525003997822833685457168039312512081580605644306390238358532142767702799742734080329318656 (-187722737167478561474383149/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257798740674437415875638776993371212728348341958343726779115627143229171126506061814729068758443358377447918033706747658623401144822106990917109881615667511958326581020307116091972692257161226441343522112804260302735659501547481390284458658562304 (-117027380165699152382343/31188790000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 185 15 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3346282562884674578213515599850114901943524179130649515346821308390747286777576459864830838167303273147352798956552477154881818400984828267088723774600375515518687964259289820006172189254939428635749430038599940206130069954935276027017025289650435 (-120205915703847292393527/31188790000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314443887938790694284324488824794460256350018207975159586105607378659628283554805506583024533743404606557416733103053709426329969893471871582658403840461915039618636600826859418446369460229107525019288654316122748209569391550594127346145301782657 (-186034682170423616484657501/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1280347487679787545680839747804433036594109064128219076633280146883510410993187195032387655089871692724604265994129001482942805144071224432887364845915473527539665402825196011988925192464037467955414085068788785928283847673594944032746035454886148 (-187357068756677937175820889/48732484375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2913723022815100052728767187229846563933961566365727151274129498481755827463027694738063776571727163906993757455852508082544981927387586227492152646000917007790311207129148096005636922651066222284790685918133700974572386042424136034787165314941184 (-119792039893438808761701/31188790000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 185 15 4 :=
  .leaf (decodeClippedLeaf 16 3346749688552015654833357053698895662999355029030466334484828909452623130142482014301623214194226196504442104972499607455242386178191175922437313958757839223934983517970486924807667664660998228038361573781418184512094543113801997471351837211918597 (-75139182769479601879066473/19492993750000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 185 15 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3078406387411944731555957276225776400417901267452167651362129643657318924529699707635413341091229304499197644549482707265958863977881906239144401256691798228204685472889150718506379543115074630241716418497488710576471002288480599319654847505715462 (-297226668184219974483118629/77971975000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2736459797817343485916264407531756058371691366586014922320735603152636983823431507837627652929657499746701583506604522418680357326902887947910358502729005374602908501932054418245462153060981809162918724728760879165532507734328303532169960616878209 (-2952675592795513271780477133/779719750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1907831765272237842931822109873091191600086010302983329782580329033486100194244860714444950742909430609870233051163717049564710669171166050867859117610814422037995533133317002013469031323408901590495736410487070964371332085264064621485268494205192 (-2996221578740170309274851683/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1592515896929059074109876788153356420649899483228532176797757923565051257026788897539873871132021332571174248120830857214613601094667182939291805968969194530341903331501818148274584181734932944611445999500660271477254444393932405732832639661658377 (-5983597258397731398843650259/1559439500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3303031581236916907354701744571174487648835704304326344406523839109350509427975214986246008734301671575560939585257621675320867190585413269324329396436275805106208855325904763328500750113968841788840123443838844543085654634972228579073435216654597 (-5932612183554128525137611957/1559439500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3256166301344156310451370143969619302404586317700645524143645216840489335118133288956447167839824538907628450274076073683822762591831253234033984725271883196903538835684049859367365971772002012908298904655534509672268116856087878101584097009741953 (-45690913681421554655923341/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2943824966517463815036796446988597163471054163918939340402323803971572708776626828817795384140995233540955603009710711427365311126101631421301657280450316192655011317857184776681817800331745365245068907597371882291491453055649764114139373737623681 (-187822035307772883074222463/48732484375000000000000000:ℚ) true)))

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 185 15 4 :=
  .split 2 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 185 15 4 :=
  .split 0 true packedTree2_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 185 15 4 :=
  .leaf (decodeClippedLeaf 16 2511256909101328730032946705776795072907351527724761703120502661772842515523785378505174236590727587751468383250633765297213888557240475976827854543163669272477397060558131272123840629418506929826394662739553049749315343165908537332189876893188352 (-186667466213301819965894001/48732484375000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 185 15 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3320995576776135085577383481870699380827037235453032308555268743528250472989694579101279396856117519052987815863910992082089723436285253377864293421733032833625449637100948914574425191802594384827415345636825102375938414052973617993293002181923072 (-186402424314372657515235783/48732484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2843076946667689406663199764018497295681378530161453788423060972539803594963764794696154440771588002274834209035635252586044712152725912084130895813389122721127245499903649306550175626570085610290562098458154780905459641333346887858834462457340034 (-187813935330633571118005419/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2379875457914414139280404272320048399436412493084792335044084331198738785881890391205696886661466046098809690726278304006633216128665506147644947267408240299505336975048257674196133332924276592936591842208719968767718590901123501547249027301933326 (-373591418893303712814027213/97464968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3330695089364425080303257972512664509588233496166973082091842589896982846329316446983787701262114492895693009607888260606712665955383552838608843916174548783573792949936541047363642143128475990679598385549152717991525180226973293225340749373034752 (-373893683210157672104656713/97464968750000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3318479260876458456293294216424279961072333585706571909970140221863280912462553238404904384688451240180575384260071345646454819888123452940928968047308257850566185152109484605876295314128704688927893249910906029442379494659003814687189973309518085 (-5960357937745014168998080359/1559439500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3008812815667673454560363880562247678629629942848013157695738693370467621819390417086531044190635567022569071762223304287668342628648414184200748042176828653067649196251478043696034790502418770130237131565227571480276824639303598010835563133743370 (-5977351359599502896396437653/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943623270430250290742764668761866179748895528578848125529953088515755843916874005479874189440820967167054468099190719564907309102219703875007778900841462870257440539236045966114317290603140839283157203307227133442548383460886817252571703543374091 (-5994474646727072315696556417/1559439500000000000000000000:ℚ) true)))

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3254568634667266341335135834480029893839644130183183748408096676154247349673805136390318196587367381593334510306610541672925124939184684129280937297993248522087679367703399486536454848356401315277195851986095966506560505919118074445218482273931525 (-5845567461597221912819616933/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343507574909478859557662806685290149316555196150183493855482030449593659796854040274673392271537296525946215564014207613624938400319010331368213718760971079558645132848483573494195724949849434538150155900047837874766700932149317841562045085860101 (-3002655774670598077016485959/779719750000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 185 15 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 185 15 4 :=
  .split 0 true packedTree11_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 185 15 4 :=
  .split 1 true packedTree8_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree16OK_packet0

private theorem numeric310Signed330TailsG0S8CompactSplitPartTbiGrouped4Support16 (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100609/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (100609/32000:ℚ) (12601/4000:ℚ) (12601/8601:ℚ) supportGrid310SharedP12601D4000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP12601D4000N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0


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

private def supportWords_packet1 : Array ℕ := #[510761911688031236173532502255653670719491901387921240672351584940395264673489123286082569659824139456479711095669958171555252291900173243959464982079695046656274790051786036061741946835911902340766280442623232606156174651719501564962805202829983562288880953329724781082316922352653324410159781840298055580134222994753158553758822766371595500196981091017157976538036100107282295152490082735798852955619652533203635,
  1019332824031610705985149695901170849414318430833381921309792636280361641668082785922060978437161175870411537484380035963591292330924233432099240781262474736755913300839162882714837513531380283186865896163861309506621656367138543424285423078688324432845492890092976862710963339952629932812036344386686817811443671948463750551165787828811544625047215435777613845001701581858336439938226315729047500501840287399821766,
  1081959192291230410154567900868202092605332994345394461174616858774209352806994433964698224341227245532430340831601275360454443688494487014566006771592621983630174668074016502246971711077685886402611580919077211446742965504433951966038796992723668008174902072535000842040579278156538748344632591345334718309945387967010567386078102134241486429757835902190475724615895329930714757852000365914563059929130439568068776,
  896207567851357339198229896338017551008137285550777642104336511419176048169241108570331340449496734393992124657548494638694935099369293295250033460987210520718363170756088016835084810180666548800934255596301770883018715599132068405491116314502916245811616588889757709450297395804638003672326613783191750878738788752346155690581041046140907907612053980169472350043979625570952106455482319151964481253764413536197121,
  1111513854218554779432661226950328631356676702500453093579515690421711226451686389861926866185904607131945786076253530227972903740002684352491203936502647225615089819663227602795731901008123089419986532548642852369866280189934443853107741170934923220244769576104740137197370259578024320115525292420881959044476658183436914913871516095889454006156698625913882323827755984911855923787564716110287542161851990423358089,
  1109287048991654675711118334231770993008573963105582489299266227927887271476521785855597662009307503175399397837335369209797218993894213075107422074379696167343144353256283942135365808839889410311388307393008954685714020024801436421600246787368664639482179517416978495758390674943161815400937045257008737372918763863815794014919363116227711514802574325388655637928371555969632748511515971099042748902459397057553482,
  857831131575829185072726478632368356096114774216588008919860232766893728672586278974913799868987906929639899571011458224685954044765349041373999550839729526800858214631233167351515580752261852668406134930113735536542534838242797203929113778604708216115246027056292181590822003776329727872135769600733192430319322582994011778970062159145703022501742859018591320136181443834527480116866526299560480363176983505850627,
  580350055503732325487099162993910415179486389159284479713638435564582145790895192074635192837810474798586015083710676712045621026521937765017945083915092014288043166634667892256333754199108896375975602467121966650418588330500161795557647973087642553771573058355404130443858872105709650734914082770422125038467913060724463491285723206218840729938069695560951732258097018261889758021466321468675189795688908907649802,
  451524102877357905932899985101282341875219780282782788030202933293256647220387780237591415551286235954875370820348721741198999185325506480703494593001638569853813216369472188265680827095562062632762867273013766778620048916748123693689423090511946128147985493969534582750441638773929098276206570381445929090053477396313992386751355213833910503025555285464778022373240351790231302520107243039370170791088766577714434,
  1060878721058856277392488392158452042380796133806520338236891700513984107258199489158056172462841069448995303165986299297837335669681224829202632496641258308937379142719288353897216923174954003262357228701855720635433014683855837988462650431004635532849691744545525749222953127623943348056341332678659017072805047986798348530915534641122734935062256505133237686515238283742494724072682823620200988641214741232493909,
  1088336893118155346300485745393701478935806677342955901408210126280679704063606715705030842432726583265923815784351548081676544815799336725447105377279831478301021239816707128732644615572304766079339444388608046774942449175784827714515467057981767646025539015395390923618057836440703734215716047670304630029736763824508337877372867664079873360535751555223320506528654563289074227133530775095151117973881788835291575,
  419631322578512841755703907141056520015824556058149576344715101955181411557112975503129831699544059298536163475676371941330962013785971442651650127539509339341945204741324347388884283381791683308247584767511919516443831012781286022234438777665084661902940478380661682665400649526720795484396717889777029379863345509593209657202584316750460181609928473591761053868033491984088757542989151694868805256755804105483602,
  9290817990574233930417305615018515282643789852814365237779728406835400169212166014120814206592337253098]

private def model_packet1 : ClippedChartReplay 128 196 16 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7673370533521/10000000000000:ℚ),(14984243/50000000:ℚ),(14984243/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1028366440117/1250000000000:ℚ),(5299531/12500000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(26259429/100000000:ℚ),(50688297/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(33281323031/39062500000:ℚ),(31572451/100000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871707531427/1250000000000:ℚ),(52725219/100000000:ℚ),(1228449/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(788104693927/1250000000000:ℚ),(50688297/100000000:ℚ),(26259429/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1304092626111/2500000000000:ℚ),(4573031/10000000:ℚ),(4573031/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1094639227617/1250000000000:ℚ),(15896301/50000000:ℚ),(1507451/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583283496161/5000000000000:ℚ),(52999893/100000000:ℚ),(12873/1000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(31215623031/39062500000:ℚ),(8429767/20000000:ℚ),(5715779/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 196 16 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3295807959710804197265381831351591487762714740753465953765299008955781335670699999536264965938884975110466130293052800427733255537402245823248968833932023469298760775654122009007292216602417664817758890349790089768206868043573151645472790607487232 (-74744899946503118024391729/19492993750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883463897231249001865594294221761939920469511609767300616807439619070786914714827799176088792584137008902218549972715945021592380023686270900312640784310422788716583515617575252075409247368449687227533939888540481193883799634485800845499304460417 (-741959672193969903886614501/194929937500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3333101461166753747464767228726761762594835393727628151435286385781694653986880031551118240342773481969571138787188024140690629125568335372344953334619586259983194627515673853978056335944993506701762634882340048954485728721502609236519390585475201 (-187081909097419867688449089/48732484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2444134071126822412964570740014131248248813115709817117784211489526056691065764294967616865146565626998011105195130314099199855439296583093847958395851841216610718773687252852001188420313563180372080230764646245274679431024779979691371956426043648 (-1192872897407368904253817239/311887900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1905813544841311160702461218692778110053175182971477359092511738880687254039339809806410699918528454679213254815902925436809659480441950432056482612338616628406875147847346942486381333485227034715422713925538762427184013449632203925105480413704321 (-184931818351712342845661829/48732484375000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1764151083323082232644829352716417174560590457863979764159178849280728199724336910863642892532044633926788321801082670629300478590299625522334937517344566887515087090545758837660688889906832454009195814272831689278803694629839963391540442331603207 (-373223863767230064790733193/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1681414230005252534426394120868134669653293871218915210128126345448730303246646072249010728542009008118804891041881674995878268041730792127396665953107516869422546043015522531765901909951744116847214110824395962627915578143154596081332529926779144 (-1492639330206327439053302769/389859875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3254068273115486280382926049089010270456756148619564907391869550244681117885899470117269316122036423360296630584928052334328531983432919659757388625684282927221922164029407038797487104623545442654077403096767146334057527729546500443598650910683399 (-371384575358389313137842693/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1680228287172660549295497391221382396296094483382354794403160306558538870667252214180205773032403696427387964579691441303352659594518128074584918328406816610705369973671520049848012382937371982827213154994853713163395792064153574879805721825624327 (-93311931566684548638586701/24366242187500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2577395225163593100526117747034684415498504202788143466401097331962035748658839098835075872403205885549447583460043596970001287767107345007801453808531345718735849487198497830624939496460549236676583634876304875203913437536096246464089572050718984 (-746807385662340978806963997/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978661561776041985828155555844803254727123419023891627571076616754274452765020043068518998665893071915310621366450071826872588454388428914732524746491378098219402860344526798507554175533751828130017294576408960375904022944965420741104337914814728 (-93240784286159933383967253/24366242187500000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1865543295879708233971642695309968533916074847336782763053044983780310743910668423918861125183991817334329756791587124262764189928368325681522185587655102570174047846751130812204406351245079630315083796232605820044058670796944287824713491274481920 (-1495876194650036508357211647/389859875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445306506951409868164028405782913257840319285613778920094874227412085045081608852595321897894295700926542769177383005921164165854277859233645374337652702037380092744171107225318444889841317672674415416964652795547755212467551568120348255581589760 (-5980362021456179994585622479/1559439500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2063165323381478334321506012934978575420415480175136392089967543736296182383937513927929374578181268709505868701022435592892946151014276704497533819590949068785820510992522112116684224492238528034758407566820014948093563657842153012246848634732800 (-745398637607661424647568251/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424243942408481464614969121502951629271409474821239983253327079314154481801753558947180183105233263335227478920133313825320044509401893827936845774574289030569444179280355372181565255144919432199230517698703559926836924090263458705042892698050816 (-2986886239354834946116210569/779719750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1060260997694438401060143429066479925940677585800997260916041511713648614848896150408783288917850693725485791048122249496438662889887982259231572432568012773251174868654305057170315533946925025005924915711761259145221711079267971799742047193075842 (-148995219457554324430073751/38985987500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2088316162179703229787191512119266550782978216048340675531737218107385851059453601415880522906866436187838279318377701007253199635729340195761613979075487804113931716173898037950067041741085550694160713891697488384019374239341080473907653234073856 (-2996029869640835248672322277/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373526842303477560600830852123507809665213625231498458386219227172829572082738359051781688347317027755356861958676213314206116441856051545933911962389588363401806646864491897660074877170155229753853784949936968425283975559759990533477663145132288 (-119728142434611277204281/31188790000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 938944784059299248042226646046112910682167070683185279363758850378950809080690060326243112869820143752278187542620113022161834320606304925535293809100462062516862613016895946966729626964369243587701970819574358054206805993631774219390915705254017 (-2991585829786641946032949653/779719750000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1141668988667203420368434219007765978359055020029590308081121359651178721904148789118501871769624964363994663965691938694964841433651543555904833336444105856871408133585936395336464812758874845185082660181783888406763089314979353217604705059311879 (-3005656455543652904340404067/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 769611234756531420426854277419686611397454669059808044486220618242604909781681204362785796520437920294762136419544548871268641756862275794531779330056760158868842542929393077986995471744592824747608711447163187717237039850911387507631718986060040 (-298666270115341218558269859/77971975000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1051410094130457504692038781916245215878896503116487195963792267437235208456391886087682856425034563258158439804392016298974208645657023129956378777630287899050948563894754197294514916330570813298469369518615392376722835187208294755190490661323015 (-375532308874466585565588963/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070168208513540938595739682109590780893499774159731736115473802452658590886884948381692245030148809965061707911444457246385328509229249583905451174907361132682614541531953956285763663210260821770005437582992924875411421766619911988731943351402759 (-24104848786561568124900867/6288062500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 892618154707444996604698833697829606286551511065993858435210699142069826263628155032639147701747994369886074538496918210358157373764195974435955125084930326407561576983935532321321127543832669562392075758169971680351137923531403679772951685087496 (-374295027768200616984272649/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518615580618470281945432044237288252710769496561680140266419924190208119377374776169034683462655339616227689411860462845465462863258263302938122601655393418377308034514258277115630611669221562858599377117568965117209933464207387237652883425222920 (-741950791317468206362491/194929937500000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2902306183947166812583358490016704409791483267156664952028584751877695880971659420047365012572570933760761350753199877324489133753783926491181571718122341206600543367358601201817460568242924642154980749779686232699738819112297101495139841648300292 (-1197811714183609274499103749/311887900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313234034023194182432588526769760692869590080492623552792659896799895368623536236478389076039395175044411328184535585538150914951023781285139547060958014099546723056826888589645740212520432767254097360643365405747303759539494064868191033042944129 (-5950936960699667122899907353/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792328121400266443060536483857443891242751201229434654534126774039857769161704819228612294912398182647583071552845664264636799288147892572087125754966114915069025925674372769608848302673377616034895406862340852209943531034850329104306666144473348 (-2997132247969938014952610161/779719750000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2576701074442357859100759360175851555860490402016407226237508956196314833711924684636621214237726915913951372079654429463910226653173367847260752380637500629125291661894410510921646268590969558388492801015717908725180519737738508359727912400605454 (-741329892290030034993411777/194929937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2372716563012776347621622072683531242593283088403993797920617226370585355925342392152148559507993800022335682378032372760231352147956833449720213581593254102054957335250460810468115651713568444668267772638145127539136884143506806212039386125799687 (-93203511814860181859951307/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2239944075455596191944897357265196367704409386033140706025340783490093710183256492985065046520345148849257191656989346090622640932026070899115246993207810308498456961086698973221029409356184167358748331893134621803464516898308005557578587203547400 (-9648549862443921743820729/2515225000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2052633090397019142737526701676829537503346791699538789950668361815391489317418383713658558038346890570337315790394993900566810609367305948982741522443841647471877673126646809248317283129596493516157077529588387864749253392582901263639705310335232 (-2998563451959946940609715909/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305569252272155213594286362420446336637708084557652056501683862277822960437351037900764655181975091159956442770258519906684738764335489137975536576401959547532674932230877670815447751563446197578472819994397066119779690170107615338652535880917122 (-5882202470530361732852642787/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1496235029998412170597783671924039084400671739334364961347072498103938317037205941083216618611709951416667330531684771880386584484548715371853755032247048329508885610259954331793814064226907868613980525303934084229034027810400842800185807451992334 (-745397600435929042602167559/194929937500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2627525800467817226347480668767521493380996753864410777075476142784635644750060904830584071132376572953065015600328448854486774735478922467448976257737817932242873050823606283830682214289522591439566756125104521057363478181572724965283840711532800 (-23871180104213484811657971/6237758000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835007931239207385225142226530827388365060074701947615664727831491035043039745388826776194545910214032510783543504181074882518578114939126999458224464525941987951771215625725253222772360970674297414087909558640575683130280236361839223582491095296 (-5975500656788865542708750247/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1516843231870374437248532572004692797726832572138099790975513350989602116980765399213961382383627704936504734054861385063776763201901551326455592475610929341751060278263973403425902041367437126332940376102812200962578340781634584824606582905966721 (-74676862514423615251983801/19492993750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1401666514383514988104813870085850064505670348223918371937095762742054362012493698531315347121908782282276798316202528968728176207145034792083915199644491110410736019742073554076186250689000904717030347318669987204871403099368766659490916702081287 (-750814531821231169329716907/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097174865125547510536373834891199668982686123322287515659515497336071682658711482229629349900672000117375984528405757645741310719892126281159563201610904615598313527408569592186230329156115678503295794681297001731904754836816941036246099922411784 (-375000457257695997556169709/97464968750000000000000000:ℚ) true))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (100609/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤196) (j : Fin n) :
    Fin 196 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough196 : ∀ j : Fin 4,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 4,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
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
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h196 : j.val<196
  · let offset : Fin 4 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough196 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3295807959710804197265381831351591487762714740753465953765299008955781335670699999536264965938884975110466130293052800427733255537402245823248968833932023469298760775654122009007292216602417664817758890349790089768206868043573151645472790607487232 (-74744899946503118024391729/19492993750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1883463897231249001865594294221761939920469511609767300616807439619070786914714827799176088792584137008902218549972715945021592380023686270900312640784310422788716583515617575252075409247368449687227533939888540481193883799634485800845499304460417 (-741959672193969903886614501/194929937500000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 196 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3333101461166753747464767228726761762594835393727628151435286385781694653986880031551118240342773481969571138787188024140690629125568335372344953334619586259983194627515673853978056335944993506701762634882340048954485728721502609236519390585475201 (-187081909097419867688449089/48732484375000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2444134071126822412964570740014131248248813115709817117784211489526056691065764294967616865146565626998011105195130314099199855439296583093847958395851841216610718773687252852001188420313563180372080230764646245274679431024779979691371956426043648 (-1192872897407368904253817239/311887900000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1905813544841311160702461218692778110053175182971477359092511738880687254039339809806410699918528454679213254815902925436809659480441950432056482612338616628406875147847346942486381333485227034715422713925538762427184013449632203925105480413704321 (-184931818351712342845661829/48732484375000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 196 16 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1764151083323082232644829352716417174560590457863979764159178849280728199724336910863642892532044633926788321801082670629300478590299625522334937517344566887515087090545758837660688889906832454009195814272831689278803694629839963391540442331603207 (-373223863767230064790733193/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1681414230005252534426394120868134669653293871218915210128126345448730303246646072249010728542009008118804891041881674995878268041730792127396665953107516869422546043015522531765901909951744116847214110824395962627915578143154596081332529926779144 (-1492639330206327439053302769/389859875000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3254068273115486280382926049089010270456756148619564907391869550244681117885899470117269316122036423360296630584928052334328531983432919659757388625684282927221922164029407038797487104623545442654077403096767146334057527729546500443598650910683399 (-371384575358389313137842693/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1680228287172660549295497391221382396296094483382354794403160306558538870667252214180205773032403696427387964579691441303352659594518128074584918328406816610705369973671520049848012382937371982827213154994853713163395792064153574879805721825624327 (-93311931566684548638586701/24366242187500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2577395225163593100526117747034684415498504202788143466401097331962035748658839098835075872403205885549447583460043596970001287767107345007801453808531345718735849487198497830624939496460549236676583634876304875203913437536096246464089572050718984 (-746807385662340978806963997/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978661561776041985828155555844803254727123419023891627571076616754274452765020043068518998665893071915310621366450071826872588454388428914732524746491378098219402860344526798507554175533751828130017294576408960375904022944965420741104337914814728 (-93240784286159933383967253/24366242187500000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 196 16 4 :=
  .split 2 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 false packedTree2_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 196 16 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1865543295879708233971642695309968533916074847336782763053044983780310743910668423918861125183991817334329756791587124262764189928368325681522185587655102570174047846751130812204406351245079630315083796232605820044058670796944287824713491274481920 (-1495876194650036508357211647/389859875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445306506951409868164028405782913257840319285613778920094874227412085045081608852595321897894295700926542769177383005921164165854277859233645374337652702037380092744171107225318444889841317672674415416964652795547755212467551568120348255581589760 (-5980362021456179994585622479/1559439500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2063165323381478334321506012934978575420415480175136392089967543736296182383937513927929374578181268709505868701022435592892946151014276704497533819590949068785820510992522112116684224492238528034758407566820014948093563657842153012246848634732800 (-745398637607661424647568251/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424243942408481464614969121502951629271409474821239983253327079314154481801753558947180183105233263335227478920133313825320044509401893827936845774574289030569444179280355372181565255144919432199230517698703559926836924090263458705042892698050816 (-2986886239354834946116210569/779719750000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 196 16 4 :=
  .leaf (decodeClippedLeaf 16 1060260997694438401060143429066479925940677585800997260916041511713648614848896150408783288917850693725485791048122249496438662889887982259231572432568012773251174868654305057170315533946925025005924915711761259145221711079267971799742047193075842 (-148995219457554324430073751/38985987500000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2088316162179703229787191512119266550782978216048340675531737218107385851059453601415880522906866436187838279318377701007253199635729340195761613979075487804113931716173898037950067041741085550694160713891697488384019374239341080473907653234073856 (-2996029869640835248672322277/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1373526842303477560600830852123507809665213625231498458386219227172829572082738359051781688347317027755356861958676213314206116441856051545933911962389588363401806646864491897660074877170155229753853784949936968425283975559759990533477663145132288 (-119728142434611277204281/31188790000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 938944784059299248042226646046112910682167070683185279363758850378950809080690060326243112869820143752278187542620113022161834320606304925535293809100462062516862613016895946966729626964369243587701970819574358054206805993631774219390915705254017 (-2991585829786641946032949653/779719750000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 196 16 4 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1141668988667203420368434219007765978359055020029590308081121359651178721904148789118501871769624964363994663965691938694964841433651543555904833336444105856871408133585936395336464812758874845185082660181783888406763089314979353217604705059311879 (-3005656455543652904340404067/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 769611234756531420426854277419686611397454669059808044486220618242604909781681204362785796520437920294762136419544548871268641756862275794531779330056760158868842542929393077986995471744592824747608711447163187717237039850911387507631718986060040 (-298666270115341218558269859/77971975000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1051410094130457504692038781916245215878896503116487195963792267437235208456391886087682856425034563258158439804392016298974208645657023129956378777630287899050948563894754197294514916330570813298469369518615392376722835187208294755190490661323015 (-375532308874466585565588963/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070168208513540938595739682109590780893499774159731736115473802452658590886884948381692245030148809965061707911444457246385328509229249583905451174907361132682614541531953956285763663210260821770005437582992924875411421766619911988731943351402759 (-24104848786561568124900867/6288062500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 892618154707444996604698833697829606286551511065993858435210699142069826263628155032639147701747994369886074538496918210358157373764195974435955125084930326407561576983935532321321127543832669562392075758169971680351137923531403679772951685087496 (-374295027768200616984272649/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518615580618470281945432044237288252710769496561680140266419924190208119377374776169034683462655339616227689411860462845465462863258263302938122601655393418377308034514258277115630611669221562858599377117568965117209933464207387237652883425222920 (-741950791317468206362491/194929937500000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 196 16 4 :=
  .split 2 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 196 16 4 :=
  .split 0 false packedTree11_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 196 16 4 :=
  .split 1 false packedTree6_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree15OK_packet1⟩

private def packedTree17 : ClippedChartTree 196 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2902306183947166812583358490016704409791483267156664952028584751877695880971659420047365012572570933760761350753199877324489133753783926491181571718122341206600543367358601201817460568242924642154980749779686232699738819112297101495139841648300292 (-1197811714183609274499103749/311887900000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313234034023194182432588526769760692869590080492623552792659896799895368623536236478389076039395175044411328184535585538150914951023781285139547060958014099546723056826888589645740212520432767254097360643365405747303759539494064868191033042944129 (-5950936960699667122899907353/1559439500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792328121400266443060536483857443891242751201229434654534126774039857769161704819228612294912398182647583071552845664264636799288147892572087125754966114915069025925674372769608848302673377616034895406862340852209943531034850329104306666144473348 (-2997132247969938014952610161/779719750000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 196 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2576701074442357859100759360175851555860490402016407226237508956196314833711924684636621214237726915913951372079654429463910226653173367847260752380637500629125291661894410510921646268590969558388492801015717908725180519737738508359727912400605454 (-741329892290030034993411777/194929937500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2372716563012776347621622072683531242593283088403993797920617226370585355925342392152148559507993800022335682378032372760231352147956833449720213581593254102054957335250460810468115651713568444668267772638145127539136884143506806212039386125799687 (-93203511814860181859951307/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2239944075455596191944897357265196367704409386033140706025340783490093710183256492985065046520345148849257191656989346090622640932026070899115246993207810308498456961086698973221029409356184167358748331893134621803464516898308005557578587203547400 (-9648549862443921743820729/2515225000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 196 16 4 :=
  .split 0 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 196 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2052633090397019142737526701676829537503346791699538789950668361815391489317418383713658558038346890570337315790394993900566810609367305948982741522443841647471877673126646809248317283129596493516157077529588387864749253392582901263639705310335232 (-2998563451959946940609715909/779719750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1305569252272155213594286362420446336637708084557652056501683862277822960437351037900764655181975091159956442770258519906684738764335489137975536576401959547532674932230877670815447751563446197578472819994397066119779690170107615338652535880917122 (-5882202470530361732852642787/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1496235029998412170597783671924039084400671739334364961347072498103938317037205941083216618611709951416667330531684771880386584484548715371853755032247048329508885610259954331793814064226907868613980525303934084229034027810400842800185807451992334 (-745397600435929042602167559/194929937500000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2627525800467817226347480668767521493380996753864410777075476142784635644750060904830584071132376572953065015600328448854486774735478922467448976257737817932242873050823606283830682214289522591439566756125104521057363478181572724965283840711532800 (-23871180104213484811657971/6237758000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835007931239207385225142226530827388365060074701947615664727831491035043039745388826776194545910214032510783543504181074882518578114939126999458224464525941987951771215625725253222772360970674297414087909558640575683130280236361839223582491095296 (-5975500656788865542708750247/1559439500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1516843231870374437248532572004692797726832572138099790975513350989602116980765399213961382383627704936504734054861385063776763201901551326455592475610929341751060278263973403425902041367437126332940376102812200962578340781634584824606582905966721 (-74676862514423615251983801/19492993750000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 196 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1401666514383514988104813870085850064505670348223918371937095762742054362012493698531315347121908782282276798316202528968728176207145034792083915199644491110410736019742073554076186250689000904717030347318669987204871403099368766659490916702081287 (-750814531821231169329716907/194929937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1097174865125547510536373834891199668982686123322287515659515497336071682658711482229629349900672000117375984528405757645741310719892126281159563201610904615598313527408569592186230329156115678503295794681297001731904754836816941036246099922411784 (-375000457257695997556169709/97464968750000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 196 16 4 :=
  .split 0 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 196 16 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 196 16 4 :=
  .split 1 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 196 16 4 :=
  .split 1 true packedTree16_packet1 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree25OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show tree_packet1=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S8CompactSplitPartTbjdkGrouped4Support16 (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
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
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S8CompactSplitPartTbiGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S8CompactSplitPartTbjdkGrouped4Support16⟩

#print axioms solution
