-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S4Tbjc_Tail330G0S4Tbjdl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T15:36:18.719634+00:00
-- url     : https://prove2.me/submissions/474e6c2f-c712-4c14-a03e-c737a3039b73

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

private def gridExponents310SharedP25003D8000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230608703418, 10230608703421), (10462892784408, 10462892784411), (10696838752936, 10696838752939),
  (10932433428045, 10932433428048), (11169663926317, 11169663926320), (11408517650921, 11408517650924), (11648982281229, 11648982281232),
  (11891045762930, 11891045762933), (12134696298654, 12134696298657), (12379922339029, 12379922339032), (12626712574183, 12626712574186),
  (12875055925634, 12875055925637), (13124941538568, 13124941538571), (13376358774467, 13376358774470), (13629297204069, 13629297204072),
  (13883746600653, 13883746600656), (14139696933612, 14139696933615), (14397138362309, 14397138362312), (14656061230202, 14656061230205),
  (14916456059215, 14916456059218), (15178313544351, 15178313544354), (15441624548521, 15441624548524), (15706380097599, 15706380097602),
  (15972571375664, 15972571375667), (16240189720443, 16240189720446), (16509226618932, 16509226618935), (16779673703187, 16779673703190),
  (17051522746285, 17051522746288), (17324765658435, 17324765658438), (17599394483235, 17599394483238), (17875401394077, 17875401394080),
  (18152778690682, 18152778690685), (18431518795762, 18431518795765), (18711614251804, 18711614251807), (18993057717972, 18993057717975),
  (19275841967117, 19275841967120), (19559959882898, 19559959882901), (19845404456995, 19845404456998), (20132168786426, 20132168786429),
  (20420246070958, 20420246070961), (20709629610595, 20709629610598), (21000312803162, 21000312803165), (21292289141965, 21292289141968),
  (21585552213528, 21585552213531), (21880095695404, 21880095695407), (22175913354060, 22175913354063), (22472999042827, 22472999042830),
  (22771346699914, 22771346699917), (23070950346490, 23070950346493), (23371804084823, 23371804084826), (23673902096473, 23673902096476),
  (23977238640548, 23977238640551), (24281808052009, 24281808052012), (24587604740024, 24587604740027), (24894623186377, 24894623186380),
  (25202857943920, 25202857943923), (25512303635073, 25512303635076), (25822954950363, 25822954950366), (26134806647016, 26134806647019),
  (26447853547576, 26447853547579), (26762090538573, 26762090538576), (27077512569226, 27077512569229), (27394114650180, 27394114650183),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25003D8000N64[i.val]!⟩

private theorem supportGridValid310SharedP25003D8000N64 : supportGrid310SharedP25003D8000N64.Valid (25003/17003:ℚ) (25003/17003:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[1077737508214510428804786243447426816873900517618600452867655448872333153819954113667055914474989060086541697611119400571969487916580734448230316310522033860679356871319221516103040357258257617869497048874782918148557849337773621876354525512151258166260477579639263078706508996980906305456187994084754182373788858454477321204777687548176933889036830783539890366430833462406734021475966956624517753074776015725400057,
  695601888506106019032866080879551160424799690741692194812651057368162926417467520461335573020621807366336468039940828215129400902734293838643249335664336640076659300877230981310550534122657035712962800347658442546640404181231618751282559170282160883976835608274956596282980668838909044896911531067793449659044698149465986736990674010501744685951377640310321638002404626053451904574118614170269073196428362626128674,
  649509634693081085267547354080823422040380676992865430986689817071156892777478520477409831948752036820743463213025662849497058797284265060054234171478789764548290446597684569865996556959896192281583193726508658967812351836316532669911819689698838694922739972041875646580459210772079968785371501068100405402387631205021227311245336983369261554815940238046403657392062710921659606797076846203460316058964386857746643,
  1029218580244117805357326908048499219765624637268085259836475447371459240032459430436485204491260380073034532506331426839366802014288422824626364481320341991941077646009996772730960986733638976518446943650903002023112487805704999279037956869807654581571548381401843140520942489652125964166937395784615154314320037558494997647448052394642240927214903646169029407189070295306894167568111015925746497722624110824520533,
  947531662739646244058299941287596748737031808282440534077844824683296946408432952198455764855113677431290931135511387413912544641221659279489107404630471197337097543289403670164503211308842611000211311782650832448085795550881552659199754064875709042821796305624838887605462027799887838921755630969948367872147641145233023805411013672837295538160944974730100179747327493173133431954188422799675579783410868012198355,
  1126958840627565152626985102945522745672210439301906482867582701911555937075797840494737743845467705175117197553576590375735949942375047496742280799033584040196360628013761504852423083095383056280878349410617858827586201704719218487126825569830895005185336780007941601198742638339861533960596341971861913086962870360494964811969120653263451662038994149565184892423466649798943877702109376220158766397170215998821175,
  1029897557757318117481984151017034587265813807679249127576226214107676903642148972844055979554328664244134850196060778993955900261174233905292594506149344224926363463837660626231278326288940474900344837786228726205787638892398965878194858216415300684943320135746287666538004116821550399016121586187488854978924913611067831646857414152808601085501481292239360040132910425197142563520919346671043386264385082019601619,
  607159353865062506615353493247954876789126277723344409621277844120697969045278328467168984478227091080109028199234695301528412790109904832839742730899526462091972306190575738302643315535501241508730539240020319798836506698785582386390312540541076890413962921988895077580203119163839215133948806957378054677671982085336902477089076767673627462284771719055778970698602471689822786281372080774300926097889094949587242,
  488665993914534604313949716760072855589307142163806921631393483581504350115635717976223506647791416572295926091642877008636309277451278125291758359988813032487700304218333275496503311947943794100443802031603429846274502806888318898625952606280113928905703298110497182774596601140060556761741169165448836198194728466299524311664856397901130969528163754712958200955867259003748864133407011738045817867060422171283869,
  436329855866717190751870728346151461752735649470803953238918753079625181663965529815760331552701287094522326026052011090421823327057789620424055772206042516528779394652899127615916227608086188212912647004300198883095185908583655527286126916227919702856906235279457217051062304993006199085339947357328092020124520811313271899103323311539080569288651223606820164421207756912138752599138821747348206857578839611580854,
  959356033019102190684045250881060064712437457992963574597278152577898919505240478012110566617133157411033643690988741414331076890434443637102787746679112822454781336815604902745237202730619780552240744807917973295958397082162691693863447205862979312367478255098144647651903167720967422665139726333674668936979257420744851817513617663925229934452117164224923570645280717738722105330660732444424255735859684888266713,
  385239494621821427162439886108721169686977097395947856887069527096789393755980015302336816838795259289294730459157470577482525168154324242624770465143045071395531302314950503126046426252899738991959666371534038877458496727648267082196128674583364996674149462670944759632600396715553901767837265696401843461228501699200143971524406730944061306156988809329676726931775428022986595278152019274260556628678130972768788,
  406757868197579048686482890198143215804591371944461366286558322642779466961996934459247074951450833070439193487364115215761403263088302513017431967111760902154960206082296604806218186738400964928670593422455553425685165632057090444461504684132356642643365103947017211419143585448258966375686132932840348505231999648578177546284286389909388464490818998266781921926934624795547357588076978234892605044568695688530202,
  458699545889518948183317774789396546516550536031329651324353043023801718570115915579482680742386916232886653688646409341502764188013244247431197957899812335842321968520450853686207434950295093522132388726451795278157885507181675116753451169259998676800133001352943274235319526583779475552191241920180328728441011516654360271104833532667145096084547379293140412609136701116416331219634011076940366672912160215082291,
  437384346448531728197895618586346955103496718810664432594794544587000871194177946264939205460714698256473443422946182484875160290388966948615896125901728194944125256770964791842665228739222158225173170945084051082431184254198468676562473606572579933344128176164963820179651044147161768274615551546521525003957043425849011863847550021110794440276896019398066184454277392833645257619406939411258994223032111688606469,
  840398063366991106066076546649843851376270219327405810676936550819154256568155663999785119644993728132009554140604490997559275511102141147228469185007273057881048863190026892059209326852892545401723277601797135965552049797800216753112922582240626800560051781610695864810318893682773448698168631911879246121427053909848630059306438635580519544442146379998831889409304346740602687775867953612833652155795138395714342,
  680714061911182042208012574232161312162656943901066503132421581528595792898718433018706928116635828345093483078276359903928523117074383093769273988394858119717107037904306989616923767137310976070594340552862331243549234823453982396484671384467928231438588295251612266331387938709800332792002143413018899058806852559604775341998756537577995668850381588343641545602009002180903451201406653434204563170105738714042774,
  51576400366322394319075195358451319862187944225163715605457570534300552294176588219345434447044666985003348181974785802245585536522481050598216215539050695666381375776541242201733499084059043339664213982755616245147319797482885806729655389605750362704649673521463756158623511957921173466021851841186062724468987769551857478709294152731105562477136133566978858887]

private def model_packet0 : ClippedChartReplay 64 286 16 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N64 (by decide) (25003/17003:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055585446163/2500000000000:ℚ),(42661523/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8749132895511/10000000000000:ℚ),(32125701/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4253920974369/5000000000000:ℚ),(15948399/50000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168759592551/10000000000000:ℚ),(10639469/20000000:ℚ),(284721/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871555810339/1250000000000:ℚ),(26456701/50000000:ℚ),(10046597/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2187283221163/2500000000000:ℚ),(32125701/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143375191681/200000000000:ℚ),(10639469/20000000:ℚ),(335561/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(2027819/5000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(18104797/50000000:ℚ),(12712489/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3276952924696060958637501827014939154915041442619300175918079622749603409463028340009417461473169637691813532580594389939383516167313229844800729104876638802058808429913089583227972621320048599525994753868962455926380830220348663246521247278792835 (-1946401611572775842421196857/515700500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3275461946250096722871700980739914222932548400446160528866106934304994666578472793497139500493235455755201523575118360103076870638351571085444270889652130332972489913643078248853053267498855030248813084257605720909708085237453951284874024183619715 (-1945516017627134206069453143/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260739569461719949527996035426209187404899863771683660087672401495695113372816258799589412724281246084143720700312186159869510561382665033106147055348144336446350217273146268263966139441805940094864815647711634297228563362560851900842671211356291 (-968385710803974022798363851/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2541908338868051217141771507733178717874343141956207979216131375755626514182462545191156875077401006475675765273061428510844586326051496580671146873470675728401323701790969274698042911991207250997974661759734833799778138600786688982671068361212167 (-1944105703934080008915622179/515700500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2719406767656155048309431464695417408889334281371842218397252185237281673156447114874665728294142268954465500587601873946648031988671187518138293156776919991729730520262462453580720943626121935755789829257624502259245172184535058739836975260053768 (-15317062345175993923515909/4028910156250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1920033997262025424130636276543000947598996695581516158612450453294909991076520614086914153476482804607107121726174345738656129096642035572635562325074252222238343213388451131463056468059480751420811048613905577173580247747743706366842226241540227 (-1944754067543474813789646129/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1223015691210434885630292184468706354531599321340135097172717129315052760393883255633261769189796935843328232959419610771639281770224239181683885985479291075612380904323959903996465132820205022579748481338515144833076459322856160478807445277978889 (-971038923030040272516686043/257850250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2807376293206325297588678459484008234473251452600949471083685678830000976177473376024608982767665222891116458889358150074574780185760577170333721391276602133060252231766041144857271760942396253309797351731084513368009023799774756274202164692271235 (-1938059458474510804732358853/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1884101317735942510968403735358452642232436888279113231816621443945577674531708647423094237025785560790510238178310357798100465531780113797983817954614333365805612916265711510535688214846831456429088982529658983536289836189512823727284026655584520 (-69748756611499589616430419/18417875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1745857359679544973142552416551121874456777007199851417188778755215298711311135263586001054715322211920774575450695558199359921506149074987939010529215435670346717110163209911055554191611197742327737084194972984706300058990412215279606631334588681 (-974940723725020187513769453/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070861421545246454084501719371652475820459542337339678196541334166929050751129870023965256475843870874618520810602221908675783718060092499111468265477170204832257499987634098213199460033556753420383980791249716636093306283335755080881138100728073 (-31397540127450640200547737/8317750000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2767649747890315684013440584124245230760678031704926368691663070455689057537645672799007865846955681850059916165076522871455217627086236462542672251422890478578550262779460110716944372489252466768678661692281856303068741462440714863436660886802693 (-1961420297135742201295137/515700500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2015937027406096743731394960690687785438096957535112777618259557435001310063691668869949365739130775992284914723081634463080999815288308361684967663406759102682522953067670727142938454739067376017502726365384455402959475273889143570694752814600453 (-391772091608858380270558887/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2033018292440899369131827630042510115597116576847135374684323820007513721041315967776697377058380915653231034853038153952434295213577107982270827234371509744840333886962751595228802304808771316235554149205942332682601034624263417312429377201086725 (-632704672488650367301851/166355000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2136503401980713268638483386396550223842045637708624932374173546963752261820777780660357197414017937945371764289329837220541520052133775476332203251748729431291891174978308036083399812366453348684382213080086928085414915872325859887473156683038983 (-1956528452467384154172740649/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1736312930520681953576440202446557319247260326013789786304010754805714505675616873788594410921281576264889970507625238235803880236070470429270202996145166693528280896345326332193824900908491723600020971829372119279225049957088562807944021238907143 (-1961078407646299478627136777/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 976478177753244559337974589059218920301338042823456740789810231435326271215577825712254934870147632913503032035993159288180302041510655126712411153198847781783447731340333645379558282531952552478302866184935928238699244895675812881500046885200135 (-139759042836699167320824249/36835750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3017831487516663250015969974097699268095387528741761583914661842575001380244382059784468837416017837941367569291326132657730108812581160703099693856926910624840905254607155737560018292701592550444362574287583064958690792723635362203522601494196482 (-97271155557042300223637493/25785025000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2788360496531114807772617542450672216080315869357774539322096969842457802238195352034815246820789425623236682712978645750950895855048669663603963525227894189265187152845664719024165480386297299770372925159775769740862142700077792866758562160521474 (-392310597706254504287610087/103140100000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2371796324927175947876904030440529362163482257480602890515451876739197590108995041002453925921994803562675138350058439887351553385743322162474161103650223105127360719033051040679220821768610855119585896641194109610054814864913793031986002322825347 (-1961722153030837982987596857/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2456430462773542722092764858176039887385326412112700367427088583959701314513417475390154964251274881441202319347334975379941226157045595787792391183882974123994216529363551006607083700333268147407143940639264574695007550043072193099735288280866945 (-1939520207497130275642153941/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1479528476118420060304907271426587373558682728197848396041058819275592862742780604038903099461007058440433538604216272138362704386650188255645040261542239676938862365934700813832535062991109097011982481560158552207017440521870400606958818502062343 (-56033885562363277819684761/14734300000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3265217245341124346988598413141119809205637766876553714526324074218036434058959346240122105370687098008239085965445844560320913775415661655001252123010226728766247307259575827839027382039665244529658412853287394761177710901882646227499824612298883 (-484857751539035405198277357/128925125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3281981154564011462226626838234728871913475860530598506184885326380790667522188671207717552354970104735740710316596500647721387328417778580426679177100021412104392472087194969833210072872395688774284497693631585133292810921522528423519065487388931 (-1949388217983963564328696857/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229034697602327404626406513448541731748386875367769684551522156142227907141703032185614261398210405948586257254387060968431618059828162891273363817139560628365824103118802761332378078223756251511992864908852910358563716338904384483728691639128195 (-1958963998917896585982403143/515700500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3271570248185913106802257369017678174002244508485817942516257875470360837256765288427103247485495835639492481468948083760977040992925899892627828173112100317548007603802403429497830450497424237414991409449443645658681928105678211999072769514402052 (-1943204517040290150687796653/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2922610991162433060100671739561673586826087357877158244412698159956232278803794942583794766317375845727251614186517611668121542999517936125823781840202391995764311484445161767887989136273871502792475418877778305641048011759133957679301205542609156 (-1955905609734780377771381589/515700500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2441647500822779955585986064394351262208178799810475817630307201302445865569628267816059367624154949390952676659879662385146584867431712536775925043189372922212941564040073559008482519536578575980902581105975815011304629058695913612833683595923716 (-391314388692509921938060953/103140100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1935365507587618472281270154948176092680166176941606364097692830035535799079046458431319994323053612580581850122762967977101721480959107789968561425567470949462435075845102045511193819337730216084037646875119265409835322010618184321306131154034818 (-977756046076560674361383193/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1867678180516278760268561055670424347504542004829096598623603581486699371721039537834200307815914893885100163766745446090260649855484014892154594410468210727727092490341852289549466349004276936629465993286711058875806141682027285795406627143045381 (-977646411379356494214922131/257850250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1800893848461966710881789078959393842478227547801052545500497451448782753307463764201720801963321544518964546160816846494832337213116257327740420752659472030318938750219340141264221678595555382274220129813520995010264407851001023214275678226276614 (-979795470657489578694923007/257850250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2125025274683246555365903333725690613732393933373709933144554674379930230930320098025346470612336205218957833341213453432790028424077267251926666626384144823874862427403633070688861069935834847472763717693215910357815509693238090010336352100835590 (-9991477512548475467613213/2631125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1576931236477398773247135588304906926480761491945043134865202855175838970848357927329758440821199746786610531405174088921554375426481403131835415853717228471755282958841872002007282973150108929821312302170383829755542525444687752933288433166852358 (-979414299217517078268521709/257850250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2021515707074867597852342732838949777481324964240478449439999093511698515906026869362051683212053672538164699997868868998277185219662786696956843901214209999740240372307458901686258372087537841391419508207049144864561752805995934708304473031524614 (-1954098192157080547140729189/515700500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2558334575672548787199469098357478071721949030124065611055433742770719678016809373318454457452116969605646892729902614459422146817197698666371119577955890763233560437830456555247002429715473862926841075703436835994035930205765209089074133545062531 (-1962300527215287285462196653/515700500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162030060602416595356418420823684627806495091596043712073333855828909379209567893316883472949668571524290640555975587699582090415588817643221832032903745932965807916954267907521500709385531563798612046497694057155805958461520035019581730285191297 (-30091095239220693472800039/8057820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1940098026643629592637685565532314491566015136829679845803008746165589307979858016544251790677144304951092056330208074856075325052377531344416631394842575638660272725344547389346988091048009517131587645141845717489413062473488952316712135779102985 (-978764022291686937303695127/257850250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2360161785806781285645985591871440120341813752503442615437440093403445386443917184273612250544012971217525744691855803601788926534026280314915452968381010224962084529208945246679577882623810820298998017825751970324321546294068197267683673076334723 (-485582815416985952303078187/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1499005720229930295515058697266728070144711867722091991738871063841786128166740463339602411101037190024357677139580777695793861395720460382460230716824001446846198304758298538201250569135512895618549690075636676156759024594020524811523461768442121 (-244309148584085579948822847/64462562500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2604450303021032023890063102866875317735814384654327864964123223671568072571141885198947852115650291468132254841649896857256617467129867484424902581849406131150665121514939346815244241211469291125326179881881604622882066284483677297013340843950341 (-19620396140234134385336319/5157005000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1966708118725399743668722976900182093865930003160251531808457018587543727789598968269870712468727495137700313462752333871983696185223258971850244828811110576764311590199904905742086753424393272916310766158696741312315070246373428323868867909521671 (-6996415559135956103646423/1841787500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402265776133738770564937819401774489589160476690955281682230622814992955371636227365955433874814651507517581764192173651589627857971770005687652987663855144844128779464696206744593592402725395399049963425564969825635935450381299548827942400794887 (-24460342046967765891274299/6446256250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1554666293488179359345395682287143394652590704760947642470648103018523391855439753480721319112894990539982091018716857311015217781437661157476326935001516253003455143370433629139070702886933808323874730420110251727443935316684593475547977842635010 (-979898898711340754844081201/257850250000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (99813/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤286) (j : Fin n) :
    Fin 286 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough286 : ∀ j : Fin 30,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 30,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25003D8000N64 (25003/17003:ℚ) := by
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
  by_cases h286 : j.val<286
  · let offset : Fin 30 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough286 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3276952924696060958637501827014939154915041442619300175918079622749603409463028340009417461473169637691813532580594389939383516167313229844800729104876638802058808429913089583227972621320048599525994753868962455926380830220348663246521247278792835 (-1946401611572775842421196857/515700500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3275461946250096722871700980739914222932548400446160528866106934304994666578472793497139500493235455755201523575118360103076870638351571085444270889652130332972489913643078248853053267498855030248813084257605720909708085237453951284874024183619715 (-1945516017627134206069453143/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260739569461719949527996035426209187404899863771683660087672401495695113372816258799589412724281246084143720700312186159869510561382665033106147055348144336446350217273146268263966139441805940094864815647711634297228563362560851900842671211356291 (-968385710803974022798363851/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2541908338868051217141771507733178717874343141956207979216131375755626514182462545191156875077401006475675765273061428510844586326051496580671146873470675728401323701790969274698042911991207250997974661759734833799778138600786688982671068361212167 (-1944105703934080008915622179/515700500000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2719406767656155048309431464695417408889334281371842218397252185237281673156447114874665728294142268954465500587601873946648031988671187518138293156776919991729730520262462453580720943626121935755789829257624502259245172184535058739836975260053768 (-15317062345175993923515909/4028910156250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1920033997262025424130636276543000947598996695581516158612450453294909991076520614086914153476482804607107121726174345738656129096642035572635562325074252222238343213388451131463056468059480751420811048613905577173580247747743706366842226241540227 (-1944754067543474813789646129/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1223015691210434885630292184468706354531599321340135097172717129315052760393883255633261769189796935843328232959419610771639281770224239181683885985479291075612380904323959903996465132820205022579748481338515144833076459322856160478807445277978889 (-971038923030040272516686043/257850250000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2807376293206325297588678459484008234473251452600949471083685678830000976177473376024608982767665222891116458889358150074574780185760577170333721391276602133060252231766041144857271760942396253309797351731084513368009023799774756274202164692271235 (-1938059458474510804732358853/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1884101317735942510968403735358452642232436888279113231816621443945577674531708647423094237025785560790510238178310357798100465531780113797983817954614333365805612916265711510535688214846831456429088982529658983536289836189512823727284026655584520 (-69748756611499589616430419/18417875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1745857359679544973142552416551121874456777007199851417188778755215298711311135263586001054715322211920774575450695558199359921506149074987939010529215435670346717110163209911055554191611197742327737084194972984706300058990412215279606631334588681 (-974940723725020187513769453/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1070861421545246454084501719371652475820459542337339678196541334166929050751129870023965256475843870874618520810602221908675783718060092499111468265477170204832257499987634098213199460033556753420383980791249716636093306283335755080881138100728073 (-31397540127450640200547737/8317750000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 286 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2767649747890315684013440584124245230760678031704926368691663070455689057537645672799007865846955681850059916165076522871455217627086236462542672251422890478578550262779460110716944372489252466768678661692281856303068741462440714863436660886802693 (-1961420297135742201295137/515700500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2015937027406096743731394960690687785438096957535112777618259557435001310063691668869949365739130775992284914723081634463080999815288308361684967663406759102682522953067670727142938454739067376017502726365384455402959475273889143570694752814600453 (-391772091608858380270558887/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2033018292440899369131827630042510115597116576847135374684323820007513721041315967776697377058380915653231034853038153952434295213577107982270827234371509744840333886962751595228802304808771316235554149205942332682601034624263417312429377201086725 (-632704672488650367301851/166355000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2136503401980713268638483386396550223842045637708624932374173546963752261820777780660357197414017937945371764289329837220541520052133775476332203251748729431291891174978308036083399812366453348684382213080086928085414915872325859887473156683038983 (-1956528452467384154172740649/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1736312930520681953576440202446557319247260326013789786304010754805714505675616873788594410921281576264889970507625238235803880236070470429270202996145166693528280896345326332193824900908491723600020971829372119279225049957088562807944021238907143 (-1961078407646299478627136777/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 976478177753244559337974589059218920301338042823456740789810231435326271215577825712254934870147632913503032035993159288180302041510655126712411153198847781783447731340333645379558282531952552478302866184935928238699244895675812881500046885200135 (-139759042836699167320824249/36835750000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 true packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 false packedTree0_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 286 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3017831487516663250015969974097699268095387528741761583914661842575001380244382059784468837416017837941367569291326132657730108812581160703099693856926910624840905254607155737560018292701592550444362574287583064958690792723635362203522601494196482 (-97271155557042300223637493/25785025000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2788360496531114807772617542450672216080315869357774539322096969842457802238195352034815246820789425623236682712978645750950895855048669663603963525227894189265187152845664719024165480386297299770372925159775769740862142700077792866758562160521474 (-392310597706254504287610087/103140100000000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2371796324927175947876904030440529362163482257480602890515451876739197590108995041002453925921994803562675138350058439887351553385743322162474161103650223105127360719033051040679220821768610855119585896641194109610054814864913793031986002322825347 (-1961722153030837982987596857/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2456430462773542722092764858176039887385326412112700367427088583959701314513417475390154964251274881441202319347334975379941226157045595787792391183882974123994216529363551006607083700333268147407143940639264574695007550043072193099735288280866945 (-1939520207497130275642153941/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1479528476118420060304907271426587373558682728197848396041058819275592862742780604038903099461007058440433538604216272138362704386650188255645040261542239676938862365934700813832535062991109097011982481560158552207017440521870400606958818502062343 (-56033885562363277819684761/14734300000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 286 16 4 :=
  .split 2 true packedTree8_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3265217245341124346988598413141119809205637766876553714526324074218036434058959346240122105370687098008239085965445844560320913775415661655001252123010226728766247307259575827839027382039665244529658412853287394761177710901882646227499824612298883 (-484857751539035405198277357/128925125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3281981154564011462226626838234728871913475860530598506184885326380790667522188671207717552354970104735740710316596500647721387328417778580426679177100021412104392472087194969833210072872395688774284497693631585133292810921522528423519065487388931 (-1949388217983963564328696857/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3229034697602327404626406513448541731748386875367769684551522156142227907141703032185614261398210405948586257254387060968431618059828162891273363817139560628365824103118802761332378078223756251511992864908852910358563716338904384483728691639128195 (-1958963998917896585982403143/515700500000000000000000000:ℚ) true)))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 286 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3271570248185913106802257369017678174002244508485817942516257875470360837256765288427103247485495835639492481468948083760977040992925899892627828173112100317548007603802403429497830450497424237414991409449443645658681928105678211999072769514402052 (-1943204517040290150687796653/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2922610991162433060100671739561673586826087357877158244412698159956232278803794942583794766317375845727251614186517611668121542999517936125823781840202391995764311484445161767887989136273871502792475418877778305641048011759133957679301205542609156 (-1955905609734780377771381589/515700500000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 286 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2441647500822779955585986064394351262208178799810475817630307201302445865569628267816059367624154949390952676659879662385146584867431712536775925043189372922212941564040073559008482519536578575980902581105975815011304629058695913612833683595923716 (-391314388692509921938060953/103140100000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1935365507587618472281270154948176092680166176941606364097692830035535799079046458431319994323053612580581850122762967977101721480959107789968561425567470949462435075845102045511193819337730216084037646875119265409835322010618184321306131154034818 (-977756046076560674361383193/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1867678180516278760268561055670424347504542004829096598623603581486699371721039537834200307815914893885100163766745446090260649855484014892154594410468210727727092490341852289549466349004276936629465993286711058875806141682027285795406627143045381 (-977646411379356494214922131/257850250000000000000000000:ℚ) true)))

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1800893848461966710881789078959393842478227547801052545500497451448782753307463764201720801963321544518964546160816846494832337213116257327740420752659472030318938750219340141264221678595555382274220129813520995010264407851001023214275678226276614 (-979795470657489578694923007/257850250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2125025274683246555365903333725690613732393933373709933144554674379930230930320098025346470612336205218957833341213453432790028424077267251926666626384144823874862427403633070688861069935834847472763717693215910357815509693238090010336352100835590 (-9991477512548475467613213/2631125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1576931236477398773247135588304906926480761491945043134865202855175838970848357927329758440821199746786610531405174088921554375426481403131835415853717228471755282958841872002007282973150108929821312302170383829755542525444687752933288433166852358 (-979414299217517078268521709/257850250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2021515707074867597852342732838949777481324964240478449439999093511698515906026869362051683212053672538164699997868868998277185219662786696956843901214209999740240372307458901686258372087537841391419508207049144864561752805995934708304473031524614 (-1954098192157080547140729189/515700500000000000000000000:ℚ) true))

private theorem packedTree17OK_packet0 : packedTree17_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 286 16 4 :=
  .split 0 false packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 286 16 4 :=
  .split 1 false packedTree13_packet0 packedTree18_packet0

private theorem packedTree19OK_packet0 : packedTree19_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree18OK_packet0⟩

private def packedTree20_packet0 : ClippedChartTree 286 16 4 :=
  .leaf (decodeClippedLeaf 16 2558334575672548787199469098357478071721949030124065611055433742770719678016809373318454457452116969605646892729902614459422146817197698666371119577955890763233560437830456555247002429715473862926841075703436835994035930205765209089074133545062531 (-1962300527215287285462196653/515700500000000000000000000:ℚ) true)

private theorem packedTree20OK_packet0 : packedTree20_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 286 16 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3162030060602416595356418420823684627806495091596043712073333855828909379209567893316883472949668571524290640555975587699582090415588817643221832032903745932965807916954267907521500709385531563798612046497694057155805958461520035019581730285191297 (-30091095239220693472800039/8057820312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1940098026643629592637685565532314491566015136829679845803008746165589307979858016544251790677144304951092056330208074856075325052377531344416631394842575638660272725344547389346988091048009517131587645141845717489413062473488952316712135779102985 (-978764022291686937303695127/257850250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2360161785806781285645985591871440120341813752503442615437440093403445386443917184273612250544012971217525744691855803601788926534026280314915452968381010224962084529208945246679577882623810820298998017825751970324321546294068197267683673076334723 (-485582815416985952303078187/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1499005720229930295515058697266728070144711867722091991738871063841786128166740463339602411101037190024357677139580777695793861395720460382460230716824001446846198304758298538201250569135512895618549690075636676156759024594020524811523461768442121 (-244309148584085579948822847/64462562500000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 286 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2604450303021032023890063102866875317735814384654327864964123223671568072571141885198947852115650291468132254841649896857256617467129867484424902581849406131150665121514939346815244241211469291125326179881881604622882066284483677297013340843950341 (-19620396140234134385336319/5157005000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1966708118725399743668722976900182093865930003160251531808457018587543727789598968269870712468727495137700313462752333871983696185223258971850244828811110576764311590199904905742086753424393272916310766158696741312315070246373428323868867909521671 (-6996415559135956103646423/1841787500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402265776133738770564937819401774489589160476690955281682230622814992955371636227365955433874814651507517581764192173651589627857971770005687652987663855144844128779464696206744593592402725395399049963425564969825635935450381299548827942400794887 (-24460342046967765891274299/6446256250000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 286 16 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 286 16 4 :=
  .leaf (decodeClippedLeaf 16 1554666293488179359345395682287143394652590704760947642470648103018523391855439753480721319112894990539982091018716857311015217781437661157476326935001516253003455143370433629139070702886933808323874730420110251727443935316684593475547977842635010 (-979898898711340754844081201/257850250000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 286 16 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 286 16 4 :=
  .split 1 false packedTree20_packet0 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 286 16 4 :=
  .split 2 true packedTree19_packet0 packedTree26

private theorem packedTree27OK : packedTree27.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK_packet0,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 286 16 4 :=
  .split 1 true packedTree12_packet0 packedTree27

private theorem packedTree28OK : packedTree28.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree27OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  rw [show tree_packet0=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S4CompactSplitPartTbjcGrouped4Support16 (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(99813/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (99813/32000:ℚ) (25003/8000:ℚ) (25003/17003:ℚ) supportGrid310SharedP25003D8000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25003D8000N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def gridExponents310SharedP25003D8000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115094073983, 10115094073986), (10230608703418, 10230608703421), (10346542172227, 10346542172230),
  (10462892784408, 10462892784411), (10579658863645, 10579658863648), (10696838752936, 10696838752939), (10814430814224, 10814430814227),
  (10932433428045, 10932433428048), (11050844993180, 11050844993183), (11169663926317, 11169663926320), (11288888661722, 11288888661725),
  (11408517650921, 11408517650924), (11528549362386, 11528549362389), (11648982281229, 11648982281232), (11769814908906, 11769814908909),
  (11891045762930, 11891045762933), (12012673376586, 12012673376589), (12134696298654, 12134696298657), (12257113093144, 12257113093147),
  (12379922339029, 12379922339032), (12503122629995, 12503122629998), (12626712574183, 12626712574186), (12750690793952, 12750690793955),
  (12875055925634, 12875055925637), (12999806619309, 12999806619312), (13124941538568, 13124941538571), (13250459360300, 13250459360303),
  (13376358774467, 13376358774470), (13502638483895, 13502638483898), (13629297204069, 13629297204072), (13756333662924, 13756333662927),
  (13883746600653, 13883746600656), (14011534769508, 14011534769511), (14139696933612, 14139696933615), (14268231868775, 14268231868778),
  (14397138362309, 14397138362312), (14526415212854, 14526415212857), (14656061230202, 14656061230205), (14786075235126, 14786075235129),
  (14916456059215, 14916456059218), (15047202544712, 15047202544715), (15178313544351, 15178313544354), (15309787921202, 15309787921205),
  (15441624548521, 15441624548524), (15573822309596, 15573822309599), (15706380097599, 15706380097602), (15839296815450, 15839296815453),
  (15972571375664, 15972571375667), (16106202700226, 16106202700229), (16240189720443, 16240189720446), (16374531376822, 16374531376825),
  (16509226618932, 16509226618935), (16644274405280, 16644274405283), (16779673703187, 16779673703190), (16915423488662, 16915423488665),
  (17051522746285, 17051522746288), (17187970469087, 17187970469090), (17324765658435, 17324765658438), (17461907323917, 17461907323920),
  (17599394483235, 17599394483238), (17737226162089, 17737226162092), (17875401394077, 17875401394080), (18013919220584, 18013919220587),
  (18152778690682, 18152778690685), (18291978861028, 18291978861031), (18431518795762, 18431518795765), (18571397566414, 18571397566417),
  (18711614251804, 18711614251807), (18852167937949, 18852167937952), (18993057717972, 18993057717975), (19134282692008, 19134282692011),
  (19275841967117, 19275841967120), (19417734657198, 19417734657201), (19559959882898, 19559959882901), (19702516771531, 19702516771534),
  (19845404456995, 19845404456998), (19988622079687, 19988622079690), (20132168786426, 20132168786429), (20276043730375, 20276043730378),
  (20420246070958, 20420246070961), (20564774973789, 20564774973792), (20709629610595, 20709629610598), (20854809159142, 20854809159145),
  (21000312803162, 21000312803165), (21146139732285, 21146139732288), (21292289141965, 21292289141968), (21438760233413, 21438760233416),
  (21585552213528, 21585552213531), (21732664294832, 21732664294835), (21880095695404, 21880095695407), (22027845638814, 22027845638817),
  (22175913354060, 22175913354063), (22324298075508, 22324298075511), (22472999042827, 22472999042830), (22622015500929, 22622015500932),
  (22771346699914, 22771346699917), (22920991895003, 22920991895006), (23070950346490, 23070950346493), (23221221319677, 23221221319680),
  (23371804084823, 23371804084826), (23522697917086, 23522697917089), (23673902096473, 23673902096476), (23825415907781, 23825415907784),
  (23977238640548, 23977238640551), (24129369589003, 24129369589006), (24281808052009, 24281808052012), (24434553333019, 24434553333022),
  (24587604740024, 24587604740027), (24740961585503, 24740961585506), (24894623186377, 24894623186380), (25048588863962, 25048588863965),
  (25202857943920, 25202857943923), (25357429756217, 25357429756220), (25512303635073, 25512303635076), (25667478918921, 25667478918924),
  (25822954950363, 25822954950366), (25978731076125, 25978731076128), (26134806647016, 26134806647019), (26291181017884, 26291181017887),
  (26447853547576, 26447853547579), (26604823598898, 26604823598901), (26762090538573, 26762090538576), (26919653737202, 26919653737205),
  (27077512569226, 27077512569229), (27235666412884, 27235666412887), (27394114650180, 27394114650183), (27552856666842, 27552856666845),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25003D8000N128[i.val]!⟩

private theorem supportGridValid310SharedP25003D8000N128 : supportGrid310SharedP25003D8000N128.Valid (25003/17003:ℚ) (25003/17003:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[455726089821544999961491097274743902209038525312521978256339240022444421039383225778566710806008112725552561858839281584946344029721524797716637213146493058575453349488877222868972753315167120578293275008330127553956295284188534672274968775789545182274947520603951019353615377875167609991629182136773440121975878864180376791921187981149902241511377990498623511674715490005213188872983141498283039448830835166201464,
  784631152114607866887195454265769996884290398321818006736830268671301975659048249407237630648930623292174975003178599864556870243482131776606410856605177566438301110003610039786179311860404438111719360878905810681153044830291100039205279456502888720846817669830889820868871797042172078646255523842775888935402917131660400535606288400546598309504242317089767174473594751353487437894481653999399325508861275656373623,
  751603883978658184569165741084984949943481214027775800853855461622101745001368122225192851393236857852926397275491460746343489215757756097667979131622041635788322746653249290172430002153896494600965617626985103600046238777700647877842251700440159589253313583529851295291291631007074252279474181303116029136312512512138676474756556855745922059992552503696602903144137403279447844083850239486335296654719117470083263,
  1051492390874410377194339566192031553788947829348400769962163101884533798513408070300462617441090172629902005219721975117318504277963033737513130204722579712317113745702439245039367355103578668383293475011615289606008616862783356608560134709340581839089516783555742041957562031354133221111928948629767347398112655113492797868614617263271396792693588947403767975144515653041842372100841881615099163162509561408552977,
  580813571739567403625543838574042312870984811075203239004064846626445464176008123028466043320093954600566153343922905755270741344295188110036565492424061935059135918494325089153969042226519829237754002791522653880211936377141168584679018742579807922682441920799633982781373294542880326554307531459650179432065466753525534317435323593045636453760022004356949054974490711476736283228687334080671864636233908484196418,
  463700571694570423574686106618584843531573618880427792943095664924097415109634024060246806817492076966752555744510995181601121495408693963515516719188545897747327652033865279326508721814822052643113181417405498042420140077261798959789256632685436507788729633405077932300333902212935217565180143000949602885104958694608300284848352145175006211467223132389232175326392911579046607551305342985969119061482290316212418,
  766182359943479431905517929015066438553263727072963519908777775873218504349617425603101279203924900841795555018859609680742044968502137626996954318460445052045836786356881044698489507260722816103257864761830274827738188537429363440916490289496594525357420461152826693742663287030088104909562545792501903820772997517651337922356911770042145443172471688412434781067660249307720330259595614273626227720808208764877210,
  723944584516071326274890502917198085911745376590628647343934746276681162643223207782039457693540986952073891429001884085218610296174421186852173841391105404369570035117948542633143872679984056318610816760619833584267960029628043362956314619462237744619471203220610518347790713717550908213141976866468026832264660031301569008514995674365686315922134050657770853449403518575313257482204860320451270146082642925289791,
  350485743898979119276168190200371284488608175718342443930773283785154611300077696284389810134819059326029250561211743744554324435082887646930488316236400167505048998615122453213191708966786409602830422681579079875483876800125543902604437721456714284778658658054114915717789053620612158955030910545419059546369078256275393630071566205645028749255061205925948433076675440513768333399151760058377560596818434137030399,
  2312064842582257702851927272614523180893703128763298855317178581146282744846207986449040612737863079556536205244828854463399265704096782517819350244711372357394204804944707791676543139647192615843228661128910704468283780998244015669750700588398687218480900043334678141352696732984351879218219396269860767355889528765651634232825416892713]

private def model_packet1 : ClippedChartReplay 128 157 14 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N128 (by decide) (25003/17003:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7660430845511/10000000000000:ℚ),(6052561/20000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(12712489/25000000:ℚ),(6632587/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(18104797/50000000:ℚ),(12712489/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5223214024997/10000000000000:ℚ),(45888841/100000000:ℚ),(45888841/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(2027819/5000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(6632587/25000000:ℚ),(12712489/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055585446163/2500000000000:ℚ),(42661523/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 157 14 4 :=
  .split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3075410443317865615711310701808895352143434980192792184785030421105158662675626791749926585870771496580888646384839436968396224425005773670698511840534160724142808127703832653767452520577556649726692020245035823720262054236318394463464001782108289 (-97184308107168643577735007/25785025000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2260975644150183534718682895148383421252642437629749875029251407547181295994255156447448964670872844694895722771865096455019171229505856624562907020713698497748709685511286508159258743568630044349394422183146920236934047459851193470059026979119233 (-980826500580484556968183539/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2387911952074985779846004451381717390973640516045955578437241474853349626739876446224145253913605681071250808976534540460333601596602960034681904466133109433051583900713564793225461341657831942211991940713734540090624781633066878124038783483195648 (-1954580435612562814157121567/515700500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2819478765448933624555096532339517494718955765271869711014609711774087650702978395880683937153801993328207562068561276076973975083533015375832792232300473356435917475950948581164490498474085086936005284024827360692962189863007548860053057228144769 (-969425429427263709336291939/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2095769022748877744803768581618728344154653542963979785649705212183274094232401629215652879362647357268916090406353249509239687985372298904424996940524227877567991117436399679766844953242857102537370640343577195792741385678749088160234171709231363 (-487643301367641532646462187/128925125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2232218659796477780365938693690167011051096504581023187103306892385475298433533131132057347753593151237041507329017828190282309614464307521192181372100125770113196388846112026782622487853083208585520990063813397807459984748101525738667569227792513 (-194636584239136078498045947/51570050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 573896571945740807506998964668792366450198233052105758618130878734548930192120083264980729961332771769531615347405482571099746438834718659610555006072953581828319229392143168839494130439648639953329338402884550663867632862698796461126590691533061 (-1946153011521077323589923869/515700500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2154287178801724225415203503577626698061303906721737149022105653670540863870310772567549726393792889758181551532281693218052570168118000683814346742142441195646307380224331640127983285499773683722250405393751770553029528466604953148170676786847873 (-391219967219187314367269913/103140100000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2573638085546910068372039465825699069101517724345480312052457621601718304765373981375023163929336158460848737614938933091434831930413042471219369136345779103504943392740749928851669016547878910490357443876169888467224562592328603468492996342169729 (-484147452260524391382487449/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344954050499098662254597528254699642740547251357148962539800025212877700176674698723788053264248580879753041532689357990112113417079338553184572499346211600401147155864311000833457698412431505402833437509004119376295896835866600900743391469772929 (-1923148406665755520686235461/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1996893620983625284218641742170189840115280705986352025342451728176078676972252526814710587312690859589597311983146345978975429457932831806428701357646043343371639294060225071363434056938098771093874425513905789248049128061697592623510427308990593 (-1900327312950496345491349017/515700500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1898579244073332947311216322251509853255068490641595873470620450547634013166917226653542011050485097786415292963724417667675009062984666383571344301174513819870999056535942048879410343939357148171552866837678479289914989033901288450193276581699843 (-1952748521616288548652610917/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1600899232027865713402454779003282920065894054784603199900055678458594920776265466159199011002988879599660719744499077786137083630048141754174088989812925153540778843730945580646079528467911400304505335931668392004372880855400746746433888630976773 (-1956283208696137509943346187/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1406421095190403706348086969099276264322747432667681745028491415778051010763849210869627606409868820359212236148255161020326194165348023352026293036670532671660594409560994161721858209419740082444969733830617800238310482112030316642151036057534593 (-383909583782260035257341413/103140100000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2104879692359496435590844831899129209116534481079312733865438286857723097536851763828269669893830429483041831814480460248610842927754207190589954106599989032287235533256004942188987346879585582508734121674659530316543533607980769231697658096631937 (-278083240136043156186357621/73671500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2100945954548068007303983844901237049661757617182924503157764483889699072482241758740077481119890718500790235374863147972841701909932195953435289759099799406475797976037242817739224295274226206874194740590655580368714944868220445925003700832993409 (-241119673325526238377070149/64462562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1883416022971375541499960883502874172323505619270222965533081320129849075945334484984952914518020004285841747054543771176027638214360865377278111998358660752994339109425428571721484174978315107995906064555776276952971772296760585915638198906335488 (-1902503975108237673896092731/515700500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1757399874991379918665781677777771208808103027937136016638218558545054718824453467583141565995797911465527135607293427420640314501941796001039352007717937313966316826244285186845612920815922264767667158855196839276176310469708257984821628364771457 (-390840946847086836457746603/103140100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2063691028597489649304491154470984476757653161799254782727246029862449510283712305975182861527846587975316568326230849206209290420370054581306731436367757565145001300977212906885745616203853921171732280275557411592081641249957291225457549144023299 (-975772458503025636358705287/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1641439457433206123312658001892377091083636877275473124512310512386737696257370775942913772118468846654230796453951832925402688838940364224332420045145665867632159256847650083575038366721955631403170350959215621908813016083425426180481988134359299 (-1941562481104168366759943643/515700500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 996026503940486678550019485747408163595977095329336061006830913362668395451631335358603554120806269640257325406048261856132748670862807763894764347099062036367066755233310524426868024390504079761472642457070592808915055530001442365525592554496261 (-196000761650452125288088779/51570050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429997761643841475553905795993868532183289619197677402839980960906164927037738788485384886036595695017175001403540127305248766139012352749540758189164581372834206029405424857249772718089623673188465036482076584865999545662393717051010206909681793 (-3839725817843963460549/1031401000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2729840907897043476043892499592338953383267910549794758839836164202131141546398382972791872509100377866615933094920066918842777181721175322344875891256418650430695693835827140645380888212104760754964323180656757848520611773189862233239242181869697 (-967667312821088565490155723/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1774047979557358892962479148107877637921873000245841858701242428710067143712191731365051982837587195819911043376637391404179207240655639229767938386788422636106392979249644566791815251509243960688164429888191816170488081185009654743079456291807490 (-971695121198895910867325229/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1880397157577683300758840540298466221177228714088919351758148998286114556536429099793337547177588472556548621328838863295678321209542562312840846264164471449363061037544897902765595330569291219693279808725685816675954450644952668412159375340466305 (-487383551837631577415370927/128925125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2076296336850358594655733595295638319819268788646020397468125592786911839123076810402155838330495433550681941259496379349618201209239070643867109623886420112620115558997534040822508451844450180453781863800307520851166179357866348932172960542974081 (-96414284881484944347336747/25785025000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1902299449141320510917743825262364012628921839985077207394759777739139199315836236344427369582531202938633474642227183679893434963615516358751095519278821534971782195746235587957489099070179829360089161435210276854871721060227249438635190776828163 (-391049592960335466626567127/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1427884079209412131928423276139104754978819292041735885104753866057358880203799490354541201870838096182041940379604820638389806262916977747795262345260425892737503527139592635449596996186414652637478806045064416198970994396066496157478579434017029 (-1951960213432095641740488147/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1298943485961971194245317573538555041105667600142924457939821092001836956291476463006706189629026293496115978912799305112655669987929501685254310956531326996110003198876580901656588548821975876622759825064098647113299159812127738231833502528844035 (-278377945165406285177866089/73671500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 686839504597585312040298698516242868786770442948745725567135426858107683075567823392102118470314490881660228552080208642502584218544822863154414695861445710387260662937429388544346788680258878992948317723693990572641537373467518036667275318903045 (-96690741706415618844283041/25785025000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 349571282488659660141385788626051563956559368082356956122201610866200860121619527954530904649365692791370367820567291205342928346843578259776147007843665060720297070513571235414732012221231699965179452788548263770884455092163312584300734961103110 (-69567058264806329661167247/18417875000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (99813/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤157) (j : Fin n) :
    Fin 157 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough157 : ∀ j : Fin 29,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 29,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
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
  by_cases h157 : j.val<157
  · let offset : Fin 29 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough157 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3075410443317865615711310701808895352143434980192792184785030421105158662675626791749926585870771496580888646384839436968396224425005773670698511840534160724142808127703832653767452520577556649726692020245035823720262054236318394463464001782108289 (-97184308107168643577735007/25785025000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2260975644150183534718682895148383421252642437629749875029251407547181295994255156447448964670872844694895722771865096455019171229505856624562907020713698497748709685511286508159258743568630044349394422183146920236934047459851193470059026979119233 (-980826500580484556968183539/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2387911952074985779846004451381717390973640516045955578437241474853349626739876446224145253913605681071250808976534540460333601596602960034681904466133109433051583900713564793225461341657831942211991940713734540090624781633066878124038783483195648 (-1954580435612562814157121567/515700500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2819478765448933624555096532339517494718955765271869711014609711774087650702978395880683937153801993328207562068561276076973975083533015375832792232300473356435917475950948581164490498474085086936005284024827360692962189863007548860053057228144769 (-969425429427263709336291939/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2095769022748877744803768581618728344154653542963979785649705212183274094232401629215652879362647357268916090406353249509239687985372298904424996940524227877567991117436399679766844953242857102537370640343577195792741385678749088160234171709231363 (-487643301367641532646462187/128925125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2232218659796477780365938693690167011051096504581023187103306892385475298433533131132057347753593151237041507329017828190282309614464307521192181372100125770113196388846112026782622487853083208585520990063813397807459984748101525738667569227792513 (-194636584239136078498045947/51570050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 573896571945740807506998964668792366450198233052105758618130878734548930192120083264980729961332771769531615347405482571099746438834718659610555006072953581828319229392143168839494130439648639953329338402884550663867632862698796461126590691533061 (-1946153011521077323589923869/515700500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 157 14 4 :=
  .leaf (decodeClippedLeaf 16 2154287178801724225415203503577626698061303906721737149022105653670540863870310772567549726393792889758181551532281693218052570168118000683814346742142441195646307380224331640127983285499773683722250405393751770553029528466604953148170676786847873 (-391219967219187314367269913/103140100000000000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 false packedTree0_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2573638085546910068372039465825699069101517724345480312052457621601718304765373981375023163929336158460848737614938933091434831930413042471219369136345779103504943392740749928851669016547878910490357443876169888467224562592328603468492996342169729 (-484147452260524391382487449/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344954050499098662254597528254699642740547251357148962539800025212877700176674698723788053264248580879753041532689357990112113417079338553184572499346211600401147155864311000833457698412431505402833437509004119376295896835866600900743391469772929 (-1923148406665755520686235461/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1996893620983625284218641742170189840115280705986352025342451728176078676972252526814710587312690859589597311983146345978975429457932831806428701357646043343371639294060225071363434056938098771093874425513905789248049128061697592623510427308990593 (-1900327312950496345491349017/515700500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1898579244073332947311216322251509853255068490641595873470620450547634013166917226653542011050485097786415292963724417667675009062984666383571344301174513819870999056535942048879410343939357148171552866837678479289914989033901288450193276581699843 (-1952748521616288548652610917/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1600899232027865713402454779003282920065894054784603199900055678458594920776265466159199011002988879599660719744499077786137083630048141754174088989812925153540778843730945580646079528467911400304505335931668392004372880855400746746433888630976773 (-1956283208696137509943346187/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1406421095190403706348086969099276264322747432667681745028491415778051010763849210869627606409868820359212236148255161020326194165348023352026293036670532671660594409560994161721858209419740082444969733830617800238310482112030316642151036057534593 (-383909583782260035257341413/103140100000000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 false packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 157 14 4 :=
  .split 1 true packedTree4_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2104879692359496435590844831899129209116534481079312733865438286857723097536851763828269669893830429483041831814480460248610842927754207190589954106599989032287235533256004942188987346879585582508734121674659530316543533607980769231697658096631937 (-278083240136043156186357621/73671500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2100945954548068007303983844901237049661757617182924503157764483889699072482241758740077481119890718500790235374863147972841701909932195953435289759099799406475797976037242817739224295274226206874194740590655580368714944868220445925003700832993409 (-241119673325526238377070149/64462562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1883416022971375541499960883502874172323505619270222965533081320129849075945334484984952914518020004285841747054543771176027638214360865377278111998358660752994339109425428571721484174978315107995906064555776276952971772296760585915638198906335488 (-1902503975108237673896092731/515700500000000000000000000:ℚ) true))

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1757399874991379918665781677777771208808103027937136016638218558545054718824453467583141565995797911465527135607293427420640314501941796001039352007717937313966316826244285186845612920815922264767667158855196839276176310469708257984821628364771457 (-390840946847086836457746603/103140100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2063691028597489649304491154470984476757653161799254782727246029862449510283712305975182861527846587975316568326230849206209290420370054581306731436367757565145001300977212906885745616203853921171732280275557411592081641249957291225457549144023299 (-975772458503025636358705287/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1641439457433206123312658001892377091083636877275473124512310512386737696257370775942913772118468846654230796453951832925402688838940364224332420045145665867632159256847650083575038366721955631403170350959215621908813016083425426180481988134359299 (-1941562481104168366759943643/515700500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 996026503940486678550019485747408163595977095329336061006830913362668395451631335358603554120806269640257325406048261856132748670862807763894764347099062036367066755233310524426868024390504079761472642457070592808915055530001442365525592554496261 (-196000761650452125288088779/51570050000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 157 14 4 :=
  .leaf (decodeClippedLeaf 16 1429997761643841475553905795993868532183289619197677402839980960906164927037738788485384886036595695017175001403540127305248766139012352749540758189164581372834206029405424857249772718089623673188465036482076584865999545662393717051010206909681793 (-3839725817843963460549/1031401000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 false packedTree9_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2729840907897043476043892499592338953383267910549794758839836164202131141546398382972791872509100377866615933094920066918842777181721175322344875891256418650430695693835827140645380888212104760754964323180656757848520611773189862233239242181869697 (-967667312821088565490155723/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1774047979557358892962479148107877637921873000245841858701242428710067143712191731365051982837587195819911043376637391404179207240655639229767938386788422636106392979249644566791815251509243960688164429888191816170488081185009654743079456291807490 (-971695121198895910867325229/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1880397157577683300758840540298466221177228714088919351758148998286114556536429099793337547177588472556548621328838863295678321209542562312840846264164471449363061037544897902765595330569291219693279808725685816675954450644952668412159375340466305 (-487383551837631577415370927/128925125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2076296336850358594655733595295638319819268788646020397468125592786911839123076810402155838330495433550681941259496379349618201209239070643867109623886420112620115558997534040822508451844450180453781863800307520851166179357866348932172960542974081 (-96414284881484944347336747/25785025000000000000000000:ℚ) true))

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1902299449141320510917743825262364012628921839985077207394759777739139199315836236344427369582531202938633474642227183679893434963615516358751095519278821534971782195746235587957489099070179829360089161435210276854871721060227249438635190776828163 (-391049592960335466626567127/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1427884079209412131928423276139104754978819292041735885104753866057358880203799490354541201870838096182041940379604820638389806262916977747795262345260425892737503527139592635449596996186414652637478806045064416198970994396066496157478579434017029 (-1951960213432095641740488147/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1298943485961971194245317573538555041105667600142924457939821092001836956291476463006706189629026293496115978912799305112655669987929501685254310956531326996110003198876580901656588548821975876622759825064098647113299159812127738231833502528844035 (-278377945165406285177866089/73671500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 686839504597585312040298698516242868786770442948745725567135426858107683075567823392102118470314490881660228552080208642502584218544822863154414695861445710387260662937429388544346788680258878992948317723693990572641537373467518036667275318903045 (-96690741706415618844283041/25785025000000000000000000:ℚ) true)))

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 157 14 4 :=
  .leaf (decodeClippedLeaf 16 349571282488659660141385788626051563956559368082356956122201610866200860121619527954530904649365692791370367820567291205342928346843578259776147007843665060720297070513571235414732012221231699965179452788548263770884455092163312584300734961103110 (-69567058264806329661167247/18417875000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 157 14 4 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 157 14 4 :=
  .split 0 false packedTree14_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 157 14 4 :=
  .split 1 true packedTree13_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 157 14 4 :=
  .split 1 false packedTree8_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree19OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show tree_packet1=packedTree20_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree20OK_packet1

private theorem numeric310Signed330TailsG0S4CompactSplitPartTbjdlGrouped4Support16 (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(99813/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (99813/32000:ℚ) (25003/8000:ℚ) (25003/17003:ℚ) supportGrid310SharedP25003D8000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25003D8000N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S4CompactSplitPartTbjcGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S4CompactSplitPartTbjdlGrouped4Support16⟩

#print axioms solution
