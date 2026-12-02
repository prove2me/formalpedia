-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S4Ta_Tail330G0S4Tbi
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T15:30:26.38224+00:00
-- url     : https://prove2.me/submissions/f44d3c9c-88f5-4e4b-9374-80e4b4b64d92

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

private def supportWords_packet0 : Array ℕ := #[813911581304568644831362453315112767272345965408263980012164222378833639386083800151869007251557208712552257656081605817885726467650179923857347576416069780393116236270500854480197519241186320688425974953451039364668505047985265884223986483199957397804384297543129136344134642082523524634560215493505430782097877092411224627466873265763313459234746716705747648938568368611561824658186903519254647211806302001002272,
  459349647502515118731446866878995031433471267482137459490634547074292206563660002827378806951081440950926267241542843041637998971152730142611581234782067143007588990532362673664381357228710415126881126066291212288285941505030641736525037848733191925589333431485308158746364041336000628762794558132862413593912585384431923792651988945450648638565843860236306297696780948150152119797467233189936428878606134429207103,
  897306078553096276137944189385674137671421516887755837681202592180537238539899787766676556180625437494051911773708897273774468139471190188649246313741049084728350686016384965778027046063195012441457704725686510054676024688206680294198520198788253731419616429806778933817610678846586792348593220369034095735754454956766515119085177041678837221546627057309136666574523527864778339439533453316284996695038623778817441,
  1076255995505884800179081198136925649627571700691160918495707158118985883002061405972981386894243702282283324378529182734820444610268910361438521568713370956804070701155818607782241139866163228871011554623034693995887217324853471564124775702270513223710471108454916569718894901847730291133851702921473039536323499021046508862606261549531175675054474377109156433891615435288139434046223291196899453534529006638640989,
  943949642358158453712611545638914471076982604094951311796525400310947866544381680360994998376217796952687609505290354081968387228821380747882899823327969398516248445443401330439217755473625424454295421788815282768186477249329778710084643599283164942534955944827840874223395016694034056390427565364336290782259044002763585301704902531630048510351803973689319175851858042149623115906405421108824124432345221516542456,
  718851130788498347591789208584438039182285594428592299302317029938568840214749597369825275121432304028724204403888676281272221218203252886761672444795597129085429595031156657178300178654890950179842984064494536094111777061507566084989403400454423823138955777785720829916043107569187978261017211445819557101917018558564961576602793783756969923174944968742309197600355864001466982442156565867235191964011696748516301,
  900188871535095768646138325928154524165593627465423174141326698097639103835988886264797967206412050245019935353669485593095573544466755863305746539419177473317987800309521984877568070938206968719908883701604491403317584628101029652103478782692020064304040228095366540620005423450651331174624226694226077615290710977543922527181639384912355273703212297582264044791197274467048037091445071290110064706496317869064419,
  948975212696529723090814526036839438800753820493746259322505659367945149616487312826002271417734422559100967664180407042399998665110153191753159203893003608207189923341392701027012673268856442725817972702577632601473104130014958560801577453885676655557328777082566352356168571819227937614818267863270866622450687898709208174116577637585733975316013755842033508410362551131158840912470292413099754428391584878158667,
  553987026941174126581040839835399664200737866590441378210559328509500126579342153062031448405719652059389814419246738889065960586718011052251339170569758213877694945403555361914223568460074640276728475185429816275639267533105594918157228998352441150451888911393339468957719974978171802264132091020482604004689850866150314811415528126257021559488697896475274208532125347611118986830277454017546860507686314588784299,
  535804794085832813164190307061145321733983944257119464415176854957490066274147540348104581826213645486568770002538501037540247574395451782485552936144344016893420574567080322173748545624369645509388056246055068703361492999784027918387332377200092845503601267528047823886779777612099439747041253633007006032380472862547077994630661353130672968541223476799303568103462025498067571554896529261046712757391246975353911,
  421295826574276998883354592507142759250360226753947811845335924030502147042258605239452346211813983504182484446961485357710527928433241668572244293351441618703040878351550417333667936426138214126287383639584851201798656805661758438179001844658939521316689447396573607798885899351451970498354017531770482274037637143544683685987751212958926526643600926002439597807713726664414140236624519436118885957973656565394193,
  831567718752119719893133022353636306476371433400524976280147717478956854458273627891822292167642288391286805728146219433169739963419272468349205256588664235346219304962973034572342051833977404681697311481842517194587293140614804559670449325180683272044521946478847378619207926546016314833244956636709505599918214911385830750346718978025195793313491012789161481720877767718050045558608496749205628815129816841794342,
  693915985063158789559663642860810169463485912892758738386096772075190795635682432999697386626665050086454955698768189053928879403168940092590887935243686325136681289496567142329237855872832876693323779877488279237560155302327993390113250480554687661814775834337381939777108430256813672157245095349770710040890592722111234445300626398510088513054426250536336299849945059247608648257921183859927662159760967975611368,
  395882260185128197302289280746242656247711320880512079026786458292832828008490132716857633053842517585458159277309248548192187462041068922464757779250410154221270698526155710022084752817262759629170771219550726301909101785596503231451669074401082247326085436308925865047558876498438544505115296652080585452329381258190641372467567729344158168142439470408564528887405202485075169529242588357939720697807210143717926,
  755706999874471247363946058497876747945686814616455779111877340981886803239749179791515093084295480687134558064532386321251189447698236307215444003549821969224769638934001939209571017277068149067140106139769861393673641510972612405527520482235813936482407582066834110959754798087148031346474466647843388669880454193621238653176307889051768191103495843174959925888294864831356806408209967628211401503092254365970185,
  436329855866717190751870734150742939863045912913950232831066674389716922655422234496451459524210221193618105702482452906943356997660696310745314451083653554525106975525985751776896075628978841270180640377862554032842849509752688596964863974392899269149888057781828829521106312931382558343264620555735423912380910208770655080518515376469451802128509038599414124266335848725067304760792327616978218859784159545987836,
  122074810393196740865237792688172911589016807853721468602523017433162796928900476829183917807771133563630378845146006440399816840186721508225982267360149919]

private def model_packet0 : ClippedChartReplay 128 262 19 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N128 (by decide) (25003/17003:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(845531/50000000:ℚ),(845531/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(2505131/20000000:ℚ),(1676109/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(845531/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(7048401/100000000:ℚ),(2505131/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(845531/50000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432283796163/2500000000000:ℚ),(2505131/20000000:ℚ),(7048401/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8749132895511/10000000000000:ℚ),(32125701/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168759592551/10000000000000:ℚ),(10639469/20000000:ℚ),(284721/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2055585453427/2500000000000:ℚ),(5897781/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055585446163/2500000000000:ℚ),(42661523/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(24884941/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24884941/100000000:ℚ),(24884941/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(66229399833/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(66229399833/5000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 true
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
  (.leaf (decodeClippedLeaf 16 3296336738464717226093432207446617398095948960657969176938830297247288055248407256075543043751216672169817617947162705609355479475095963327740920445026181589242798151244308782912884967528779759260954850294337378711483197218549410211383606987403520 (-1957914980075577169108060461/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290337140384870812455673696522185702368558837805836866511344614679491733466540966831278366812259157637468015122925010339910221141744013729623548648853458079676469123931337213250220296895562902381512418647876718007619031130250548306316259405541632 (-977175732610937390003705751/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295949081985012561175703870622045067557328406763946153486255445795311917382577799746869340195548183052992592522812872776846459159139955843764176585129731323341203008030766565143942878635219321923891525323181241917921946578072787825046866146046208 (-39153694674213056966920509/10314010000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296321761479174624800242756193129450078772087343399728683413302339758764147506153419074338680884226752028371791176647167900008082775677986797088545375662904241738406687081468079451699846483413142014512674952772387604196797045728622378406739964032 (-1957906029860847112630864989/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290832865582865159053607971212672926106602738741651821096559400555520019415154617883164839155804173351212514730988338332734404563227961926933968798042945772319021188521199543107992092881442415933432213965515613667817085279031992112622588734943489 (-390929163105285040397063307/103140100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295917148447142597491503740281633971521360421686917066504800249443272287607579777856755467846788951789180210843781059518206277689710364906750090314574231698493478918049460641626541587083930208070230841883452899095868123669591885589479775040200832 (-19576657180266362831787/5157005000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3283507661024376382501562696527461765427179230680402734822265907520773566515579226078083243499388424397365532609121551175758454129872813693446348928860395360259430029390471870109597322748464840143454163638585321422904893026122015058243070671401218 (-1950294932983077764646878037/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301245126401395805328653926760333433346831880384115514161592381891758709949326324149295949496955168132905238255508450704450951686392378903049058826351253476181798098750688158840803295550886975692954624090444460677981902766077953187498221687746818 (-1960830374318250473273046513/515700500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296811235413638534472546239089810759257685751883711166368341910569836455437098296052825848180564615672985031219995259685835157838797282122281140957403609305129605399256043971898851885475793390824156214738139805521705796347045994743345651386634370 (-1958196788301802790250385011/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290210604392234966140068171032502813656339925338960219359854362871576227805733897462205316622907727166116844509988107767641957513030370128908938510277369615531087205891899152335345315389690449685554030755331378590306140362697580654134383376285826 (-488569052928977783936354619/128925125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291726796267773531913582072005459744478240060976792284478116135199814621296362909992151062339046269099417085342101444536787293570306354773500740171583434860946463320218479418193852556341844554179552670395136563230128802113228489996696968750219394 (-1955176796692457015487203487/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3286820804648781949697271749591996886165974994289782304178099172409446561927271341911668536109668725685584242002490250009231778970452838993461573830126802299600973590325165459965562204139783770708237660317277689042994179910653953087326375173107971 (-2440328505366369888087/644625625000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3271307825352275587550146640919045285768543736381994374813172583789110682067788234357615239042061955419578171336505208266742913401448196801543963001075996968818038670411740875793333642779923981467618094008541687824256510655125019954849809563984002 (-388609725441903124079376693/103140100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287539908330278084209911307388042063004008789864202666025516943090954760949142872967385679451362072733356369441096335458167197657662139136666479150855429118024310487475395255936003906759566312074535704495344514075469908987576352236680192408424578 (-488172477593157041962567119/128925125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3301062042520736286474983711293640581243660990822225271502651879489291822081780065538361377689430245995467203338805531656224797839058508952865779277116113708588495713897421107458002168531904758971151058781991661967722574145293646916541026299228420 (-1960721600286167321837853831/515700500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3300899249199621042887258279472126570204021940726516539689594383830123400213744436995587350556489267849953655652764296892077364331802796196595010575468660739295609540119708865678799327447619905008957847918336370655404339045367139628267981875392772 (-1960624932050428910373053487/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262332209080854031083175548581380797197699377466906778469340129858620929078096629949567834831509993134325954443003572404875413252156480230304952924564171628202283808546336294241096288445710016473293570202178947646180985409612745377272210788458625 (-1937717412251670739220896857/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271762865243456661884983862735005626673120186693675900196689986186914987312684415954523456489620381100275643858875818632506102731997375519690667845156605335824697541979682763283109005792005799195930153227322713476294185147578803101360767508693121 (-1943318875836836779455734667/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584137212881587659080225926919761717570154259256159378547255251133497476508805879306149887801563282854183576707570510659753174861281663200529684576976576616871698325106445245228523348328202787323414518962606791355781649484622683692697521746604295 (-1959724712491714961447397807/515700500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3230521977384036133043750861721364826992997445055610027356971586471308515696654433143874642793072855362600128021736880832291711369553754969599151443812204361362512719328767450012261021970081666528074620016787362394678206791856308875087138244661378 (-1918823185832012392083503487/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3223199637987998333676193288627989038428910345196734112494032474661406018596075331477997920024337053368089324776377779111716402690214768923537165226210937441030552883531603420394318736619300180443978843356489643390550868733862336534515338179948673 (-1914473954102358986942453487/515700500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3245416185778716542169726775784438816033378600229982411007205813782678808308184320775613474715758942248447094104883094730664965152052627490157572663800135621274385311339095087652634054311087431260048923309031139692603666140974651613656109499551873 (-38553396590504645290803/10314010000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2313687027556177833354122335082759878001045079883213237607043490703130863159005038344197208651976497196079167890539670476164452104046511632898822728358992822883075020154672399673609260841495815035979612674170334351603676983265196445502377671274625 (-1956295843996243598018325501/515700500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291273788037239633357959434203697986095559490197229587372978546835220448284924607399732167690676192202832435724757191623817447754367963299464282747434679769983624805560551848469189509623638690312706821149713062351617430791834699700287813845725444 (-488726930043293764255874949/128925125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3236347660103068343534618156478159054400180705299609643740886305089403893226999059043143610352966313444984179234586166874405870412729723855187802595362692599189589115823872470621642275482278046578808024509299531258338821983912726245020877476016388 (-240285430157433242111668707/64462562500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293265101988052904641476608615221287656001628114311991930651503900298470001036532986463960020934869823909397906787756914932540277153671587854547504328741050526272646249198830607460670589880413786348891875297209892179013368402834483536121359618308 (-978045247043708474382713193/257850250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3226593448958883580291639702031951115208233845220223321623371360719965765578355356772107207367389440943705524551817257402867682168460544358099707076825981258300912678782518846876625425446702370245142631621117486250956880348303250543017647064903809 (-239561217855144578948373681/64462562500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2696994763692373115160114433745158116993085367674443709258486247084376135397317079188238863461195125090548936708235913214563420621034101996977338092024099911675718267740413186734965630175898929294736743807727143890673480798382530288972835146510599 (-490399004682421030444120023/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283321321277294747179359455460751284975860033639321608964678909821120797813547270224657990492884275113649902015509186047568957270819907809704647528509740023172313764278943987236479586095486406264392580264330517044625955796915485544463224200462465 (-195018421580041107423274287/51570050000000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3244271449191565440724431342211405084562503898411594400405059307171714621410038554125471750604622748387414860412574399838439130441963737240717000980921888610687081320693633722278133562942278011176278533343887336904413843500757553553255011197304961 (-1926989900440495659628152939/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222592848674606695222637816416638455567438453523731029106680578481943695864595980491272934953289568659802652892014951091595400015634138030996400839615813152967817175541312024846168587385059127838419183771781185962653337590333469310261932896350337 (-1914113561421301249085203143/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2190510854645167213952422760148186496855813338871634707656168782276646236309239158762086220408342398464752394065749155749301946707852496884705651613105740390081066772494962002372521550228797944599370073700497188333393868240912762410593080409178241 (-488777314836976620269994087/128925125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268269554994706257536738968795602091507533696724226580167233990987239907854556057845747992756251367611106243613108858569225957008834734238192821568975204985540159039158958927327539315185826403776841889286406536568609344694149814090500831643906308 (-194124396023209025996997231/51570050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3187107681476535738329166921553656119442848396343244859527262033457784350264630927282707660612225191359572338152222890690605961559547179406994668823250456488630846219345488775652005551018476509022232832011223280548972058949210461131837704149700737 (-1893036520828451468834953143/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218491915610659510152259126289796270316946491483585461867732986622837490911983511917035579947296232711245147208464978723382288047815584091133589906073307559230170365580346540867122137265867296787441575236145446404294863970995878262227923196518529 (-1911677715988776057853846653/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3303846199015777586674906419916193197899906627641309095488954404273871788848488565109582832568101889699727714807570596377536431109562710075012099159921100859680171777883004723128257789607124467453587426001225106772643429728225293241887069147402369 (-61324228145015317303603023/16115640625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3047711954161515589311275449182902021231987872717363718546207100062741405816245831974476687071098478183013785122775613795028751209249756679369335749050072082954965295370119302415922787088191400387017496032523221892046542030016325552304054960013441 (-1953172159846519760243082609/515700500000000000000000000:ℚ) true))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (99813/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤262) (j : Fin n) :
    Fin 262 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough262 : ∀ j : Fin 6,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 6,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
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
  by_cases h262 : j.val<262
  · let offset : Fin 6 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough262 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296336738464717226093432207446617398095948960657969176938830297247288055248407256075543043751216672169817617947162705609355479475095963327740920445026181589242798151244308782912884967528779759260954850294337378711483197218549410211383606987403520 (-1957914980075577169108060461/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290337140384870812455673696522185702368558837805836866511344614679491733466540966831278366812259157637468015122925010339910221141744013729623548648853458079676469123931337213250220296895562902381512418647876718007619031130250548306316259405541632 (-977175732610937390003705751/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295949081985012561175703870622045067557328406763946153486255445795311917382577799746869340195548183052992592522812872776846459159139955843764176585129731323341203008030766565143942878635219321923891525323181241917921946578072787825046866146046208 (-39153694674213056966920509/10314010000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296321761479174624800242756193129450078772087343399728683413302339758764147506153419074338680884226752028371791176647167900008082775677986797088545375662904241738406687081468079451699846483413142014512674952772387604196797045728622378406739964032 (-1957906029860847112630864989/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290832865582865159053607971212672926106602738741651821096559400555520019415154617883164839155804173351212514730988338332734404563227961926933968798042945772319021188521199543107992092881442415933432213965515613667817085279031992112622588734943489 (-390929163105285040397063307/103140100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3295917148447142597491503740281633971521360421686917066504800249443272287607579777856755467846788951789180210843781059518206277689710364906750090314574231698493478918049460641626541587083930208070230841883452899095868123669591885589479775040200832 (-19576657180266362831787/5157005000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 262 19 4 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3283507661024376382501562696527461765427179230680402734822265907520773566515579226078083243499388424397365532609121551175758454129872813693446348928860395360259430029390471870109597322748464840143454163638585321422904893026122015058243070671401218 (-1950294932983077764646878037/515700500000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 262 19 4 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3301245126401395805328653926760333433346831880384115514161592381891758709949326324149295949496955168132905238255508450704450951686392378903049058826351253476181798098750688158840803295550886975692954624090444460677981902766077953187498221687746818 (-1960830374318250473273046513/515700500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296811235413638534472546239089810759257685751883711166368341910569836455437098296052825848180564615672985031219995259685835157838797282122281140957403609305129605399256043971898851885475793390824156214738139805521705796347045994743345651386634370 (-1958196788301802790250385011/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290210604392234966140068171032502813656339925338960219359854362871576227805733897462205316622907727166116844509988107767641957513030370128908938510277369615531087205891899152335345315389690449685554030755331378590306140362697580654134383376285826 (-488569052928977783936354619/128925125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291726796267773531913582072005459744478240060976792284478116135199814621296362909992151062339046269099417085342101444536787293570306354773500740171583434860946463320218479418193852556341844554179552670395136563230128802113228489996696968750219394 (-1955176796692457015487203487/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3286820804648781949697271749591996886165974994289782304178099172409446561927271341911668536109668725685584242002490250009231778970452838993461573830126802299600973590325165459965562204139783770708237660317277689042994179910653953087326375173107971 (-2440328505366369888087/644625625000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3271307825352275587550146640919045285768543736381994374813172583789110682067788234357615239042061955419578171336505208266742913401448196801543963001075996968818038670411740875793333642779923981467618094008541687824256510655125019954849809563984002 (-388609725441903124079376693/103140100000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 262 19 4 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3287539908330278084209911307388042063004008789864202666025516943090954760949142872967385679451362072733356369441096335458167197657662139136666479150855429118024310487475395255936003906759566312074535704495344514075469908987576352236680192408424578 (-488172477593157041962567119/128925125000000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 262 19 4 :=
  .split 0 true packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3301062042520736286474983711293640581243660990822225271502651879489291822081780065538361377689430245995467203338805531656224797839058508952865779277116113708588495713897421107458002168531904758971151058781991661967722574145293646916541026299228420 (-1960721600286167321837853831/515700500000000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 262 19 4 :=
  .split 1 false packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 262 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3300899249199621042887258279472126570204021940726516539689594383830123400213744436995587350556489267849953655652764296892077364331802796196595010575468660739295609540119708865678799327447619905008957847918336370655404339045367139628267981875392772 (-1960624932050428910373053487/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262332209080854031083175548581380797197699377466906778469340129858620929078096629949567834831509993134325954443003572404875413252156480230304952924564171628202283808546336294241096288445710016473293570202178947646180985409612745377272210788458625 (-1937717412251670739220896857/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271762865243456661884983862735005626673120186693675900196689986186914987312684415954523456489620381100275643858875818632506102731997375519690667845156605335824697541979682763283109005792005799195930153227322713476294185147578803101360767508693121 (-1943318875836836779455734667/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2584137212881587659080225926919761717570154259256159378547255251133497476508805879306149887801563282854183576707570510659753174861281663200529684576976576616871698325106445245228523348328202787323414518962606791355781649484622683692697521746604295 (-1959724712491714961447397807/515700500000000000000000000:ℚ) true))))

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 262 19 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3230521977384036133043750861721364826992997445055610027356971586471308515696654433143874642793072855362600128021736880832291711369553754969599151443812204361362512719328767450012261021970081666528074620016787362394678206791856308875087138244661378 (-1918823185832012392083503487/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3223199637987998333676193288627989038428910345196734112494032474661406018596075331477997920024337053368089324776377779111716402690214768923537165226210937441030552883531603420394318736619300180443978843356489643390550868733862336534515338179948673 (-1914473954102358986942453487/515700500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3245416185778716542169726775784438816033378600229982411007205813782678808308184320775613474715758942248447094104883094730664965152052627490157572663800135621274385311339095087652634054311087431260048923309031139692603666140974651613656109499551873 (-38553396590504645290803/10314010000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2313687027556177833354122335082759878001045079883213237607043490703130863159005038344197208651976497196079167890539670476164452104046511632898822728358992822883075020154672399673609260841495815035979612674170334351603676983265196445502377671274625 (-1956295843996243598018325501/515700500000000000000000000:ℚ) true)))

private theorem packedTree17OK_packet0 : packedTree17_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 262 19 4 :=
  .split 0 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3291273788037239633357959434203697986095559490197229587372978546835220448284924607399732167690676192202832435724757191623817447754367963299464282747434679769983624805560551848469189509623638690312706821149713062351617430791834699700287813845725444 (-488726930043293764255874949/128925125000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 262 19 4 :=
  .leaf (decodeClippedLeaf 16 3236347660103068343534618156478159054400180705299609643740886305089403893226999059043143610352966313444984179234586166874405870412729723855187802595362692599189589115823872470621642275482278046578808024509299531258338821983912726245020877476016388 (-240285430157433242111668707/64462562500000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 262 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3293265101988052904641476608615221287656001628114311991930651503900298470001036532986463960020934869823909397906787756914932540277153671587854547504328741050526272646249198830607460670589880413786348891875297209892179013368402834483536121359618308 (-978045247043708474382713193/257850250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3226593448958883580291639702031951115208233845220223321623371360719965765578355356772107207367389440943705524551817257402867682168460544358099707076825981258300912678782518846876625425446702370245142631621117486250956880348303250543017647064903809 (-239561217855144578948373681/64462562500000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2696994763692373115160114433745158116993085367674443709258486247084376135397317079188238863461195125090548936708235913214563420621034101996977338092024099911675718267740413186734965630175898929294736743807727143890673480798382530288972835146510599 (-490399004682421030444120023/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3283321321277294747179359455460751284975860033639321608964678909821120797813547270224657990492884275113649902015509186047568957270819907809704647528509740023172313764278943987236479586095486406264392580264330517044625955796915485544463224200462465 (-195018421580041107423274287/51570050000000000000000000:ℚ) true))))

private theorem packedTree21OK : packedTree21.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 262 19 4 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 262 19 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 262 19 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3244271449191565440724431342211405084562503898411594400405059307171714621410038554125471750604622748387414860412574399838439130441963737240717000980921888610687081320693633722278133562942278011176278533343887336904413843500757553553255011197304961 (-1926989900440495659628152939/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3222592848674606695222637816416638455567438453523731029106680578481943695864595980491272934953289568659802652892014951091595400015634138030996400839615813152967817175541312024846168587385059127838419183771781185962653337590333469310261932896350337 (-1914113561421301249085203143/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2190510854645167213952422760148186496855813338871634707656168782276646236309239158762086220408342398464752394065749155749301946707852496884705651613105740390081066772494962002372521550228797944599370073700497188333393868240912762410593080409178241 (-488777314836976620269994087/128925125000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 262 19 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 262 19 4 :=
  .split 1 true packedTree18_packet0 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 262 19 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3268269554994706257536738968795602091507533696724226580167233990987239907854556057845747992756251367611106243613108858569225957008834734238192821568975204985540159039158958927327539315185826403776841889286406536568609344694149814090500831643906308 (-194124396023209025996997231/51570050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3187107681476535738329166921553656119442848396343244859527262033457784350264630927282707660612225191359572338152222890690605961559547179406994668823250456488630846219345488775652005551018476509022232832011223280548972058949210461131837704149700737 (-1893036520828451468834953143/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218491915610659510152259126289796270316946491483585461867732986622837490911983511917035579947296232711245147208464978723382288047815584091133589906073307559230170365580346540867122137265867296787441575236145446404294863970995878262227923196518529 (-1911677715988776057853846653/515700500000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 262 19 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3303846199015777586674906419916193197899906627641309095488954404273871788848488565109582832568101889699727714807570596377536431109562710075012099159921100859680171777883004723128257789607124467453587426001225106772643429728225293241887069147402369 (-61324228145015317303603023/16115640625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3047711954161515589311275449182902021231987872717363718546207100062741405816245831974476687071098478183013785122775613795028751209249756679369335749050072082954965295370119302415922787088191400387017496032523221892046542030016325552304054960013441 (-1953172159846519760243082609/515700500000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 262 19 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 262 19 4 :=
  .split 2 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.checkList model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show tree_packet0=packedTree30 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree30OK

private theorem numeric310Signed330TailsG0S4CompactSplitPartTaGrouped4Support16 (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(99813/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (99813/32000:ℚ) (25003/8000:ℚ) (25003/17003:ℚ) supportGrid310SharedP25003D8000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25003D8000N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def supportWords_packet1 : Array ℕ := #[1049263471924643078895462993429934643359795691654473933489356607210364869527278358799773179931133153122693681216963355273589271169407667007029708767307746779770725965616143823874377762880715337389657239830784849215912699396032795914605773889252541637694721035964006197765212895654591132200756373136291170342289538770936613053859458051401562277562914165007023344935681081495412249108033547073059835198886368575576581,
  586790293463176076677032097746562520282181398568745812760475299467272282756254681087326795981499389546141520392428274927729211549647417886569223358131727598739517069158131489362294886074803382570244390297474457196616709754730095187090808496383746790695721650873554089111804335091053817029416202637442632914811312820999965685482892416695743951240798130730803174216035825938038017953706455345818068113187558897006392,
  1177023371609451623129082257145400204303230630831458840659814639678147372022126600860846601279592049717827633228321441539456427162863946029938902349206352285231967119738238579105199015562050872327416925057913726188914781355424451341306114162863800198587828263201747916836274127771892501466751675368659149971489732327656675387207401888857207398630289633120681170246414558471714809991723374523964067289351561897169882,
  553987026941174126581040843084054254279738119202928790180451578831063085825323315247658151586952338811243787296730626728832772638372181617523790475736935578316770252831695209101479947506303014021905792638663134689057287025915332470150631928522274435929114073846244762141031526484909724868070445636819134634157229156647746525991590239761793650749396883582763059104232983419618646972059333897268404350055441515130718,
  587919442464611798966932161884253539515164375042514539604601055725506998818689473433696013184365851719111371985797586033254247108057679012371758000785468438617516429655429694703096631374847138729075387921571087539507409624137127840565678952307610367320733835455718191258631304542076341970940513275897580842897762246938811376153963780722276143040650350881679045129619298796458036174328047839249264081224082502131416,
  897505602824884198162434399882650851110007276064928759587772462408762757308474430848617328479034262223179034414276283478488869734803668717803068099465562377822639716040722369924482436984273677013212461458439664919429623473767437900769895705899494070767129237076970388553924348484233018180873558427322881046716268480503791113868448997988617447177573147713762362065612615538917817493747585204992087692503083367699818,
  607159353865062506615353497235697488340568921054930713840387170812188150354105660323461462135769616640606470570547336664752801410361692978316307917421142948290204133011315430383235062250960243033836285952491668389824981562236856320668692754343923748146712455921182306096914129294053517558682086540667137286024488821849147948688830709645225259707347207883855912199827874945631163789372469264392733683583605652668658,
  1149054653568948379470827352833564250580385765498615529692305055085770797278179791487428799528378983979204652263156193647333894203011843926571991453891036749007992393747973334067550122405219298514471521004273349312949505832228068491237709314513190783152364505092824468854546185999788520335210487443047880967318786955736096491218683456353816827814684668958975081927878109099092419706917641532098394410565887350930723,
  1061945726727435216391645924037739611566725853366892172043052640288766611479589289469519860809771522888666423660563741905573707856824691490308589297237768900938849194920662811960316556001797605334629166417230128575592392631499117512284453984889739219563094714132146375499480054228862029257456545049756199278607558507612768339712098811353602735541607564444267607365777191529133173240838681373530636362152443956828446,
  1167787637297363757563276806743881629405025354636928470848018110336258430983607182370477586428041059701383544246239192506826665911373530799147727977670297853376830242481740615013498175579102621206969472646127294969617279892306637355479931742253738234787916112638333207790679852555723242136967669613779283610337112639525829982433337158382098110131702167669823661643785925202713539930783300307196174054229991167784371,
  416556690482748733750176429002229670731322179759482073011698902775745805617461676453736023211683341176581749232752968257919614857402348954088136065218733548906493288411139600863452352055496472219207396250498337395332642991752444328898508154169476385046836358986189383108648719009957050444330318823310017341365978081855961127711902574124947856788401351585370408938083649814291138320261263329599537531904923103591738,
  842232380124367102472775353453454419981912103928915372774995561599440129119044791202045954727800319578585635475798947460627092399905965456782727802389939784080442988328910793021948729697902193813978742367633202760978755481211491631919934322722812250599589451124798279351731652780380709223101670704646042611840007339081679899799866382496302106305335282708152460052859666010271914725555046268772949384408808078064272,
  149355501888441936390378911031313601012111756083441637614179729118200787519493596597643552838310131047142172870759811375657748064173362008914238932274409891]

private def model_packet1 : ClippedChartReplay 128 198 16 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N128 (by decide) (25003/17003:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8749132895511/10000000000000:ℚ),(32125701/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168759592551/10000000000000:ℚ),(10639469/20000000:ℚ),(284721/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7660430845511/10000000000000:ℚ),(6052561/20000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(6632587/25000000:ℚ),(12712489/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(12712489/25000000:ℚ),(6632587/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5223214024997/10000000000000:ℚ),(45888841/100000000:ℚ),(45888841/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(24884941/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2187283221163/2500000000000:ℚ),(32125701/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143375191681/200000000000:ℚ),(10639469/20000000:ℚ),(335561/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩]
  capPower := ![![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3302780540912291560551614805724339812378940067378373857211777320564245759682447099994290407136368008527199953839264505789064888835213916627071624710775763559605457169459130490154073560462890658120975686155236989877807573593771679565319086305652992 (-245217800566871731158387543/64462562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217441989853726346941619037360709916808656989217956299128942257215430929539605593098471730935617230234845067447217766160139790278076533956745349523206025475866291678215038570808637736187390875976805473748514680570223278830295951936586682474377472 (-1911054124696235074725353487/515700500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300278238261696431361870375728039144135352479881099232013701590796402518719024041189658893252741521538647397567333972883744119322489326986418775882675045930488406089265972998255008588263622375838922141841744626422366426376401539054898989152022787 (-1960256072617201860615747201/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3276195037133742932844704884482229830160517351993870260013605416684856612769196162527840501741115251869135039265753865519050032379522723017926298421563982027917636747301165837116250530622843603385615684552540106760577739891979308662099510129315969 (-486566174008912004669411469/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1353389282434592354998745023060642554062349749670997626195503548538862770638906774298422891051370114622475340835493968234054682226752193614061410603436268330281076171160487383006644774788761999937726492437575889404799072506085993879585205926707460 (-490108979776576319510298249/128925125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2866362877273080641577594777553077853932183630791869073801057416432278913131943947670085267431163502978774659667899342592075419430182260132435748073517199999902081376914234138976152735275649680007401457375395112744908005547323546940576391860269312 (-979545660066733576119721857/257850250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251710348605521715266480181536497664546419591072196316844882790693188131961316190904738057582108431133670259129912481974655610474461711682509698806293927392549022333373890569549295052398005360317355713768437769939891398010279385970637494970437761 (-482852094071893528295062551/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279704236010633964896754707307763593750027800049431124411643916307702253333402081996130414933166674107552855566721380872597324568688582639343923599009194092593204819780292643532617066215071864287271594523857330983340932031339686728008356486439174 (-243504476772594583490283327/64462562500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3090728852036975142704642161367475405573885060528131385907806536421097383583229413278856801000230996322969176153442349241185702020693474353648546906999773358130499897220368460443857223751848088727812179521091996588602107514890369763753121354133767 (-971498053663738911354751569/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656299506951468067916442958905189481332480852653393210712814548857902797821432335732013370513851611094683032385333699567013611658653002967785919022968102862010134131087257426776198562775076427969970543267706400265374789042162222214108739772539009 (-1930509941635103237936481993/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1733186256878014178006268919148297528315748662047430932122512325594515454597233421537140523892433517398707022536442098644134823533004586080242421549335236311640209836312312570531083868194592869360026211073844674304032367573371271710873858649923849 (-1958252775576884556548857263/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411492901574550303492473049800719751334762901384441324819433441012680926687095938985906413535106811021686414489189037631656466097468774763327993753597804599533426017117376888498406638396526487658212846999157377205874062192930806511102682023846154 (-977556361576282788912786063/257850250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263229395632184712362175443418252905159465691432418871038319296955896011969019396884707954334861586941980767271922274093824084010665235222601271908250483712306728951531799844453383280913300331502478668219885842581418622079417066619579292480762123 (-484562576452614693975227997/128925125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217802635665592630735359420827873999710958862789851279960351662181604195627215516471959362704854897811252821225937609078504858686652141286981341997537578968950037714878628546185209584393135626976298010559981845752410083914621672812495632191291521 (-955634158310537947212796959/257850250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3053699179948957777878591795866696997577062635450323889608546338720214041390297536700442899313365350684992635063156618056383020458713866771240578622696037578031581158762673256019242113009102781979610912575215051657767620069725796658670465544999041 (-1942568014205292143444803143/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2441851708764786302998822380838841618100462696687752761345943733312516706812482871995859103969586111588364372873034843760164216035800188752293139240143648841291783482887289190380309824624996857628545152926620010187256194957820245610077907477479553 (-60646154508880698451356027/16115640625000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2635729333599318701455033076089008844443581186132256433677219752585462897247229552592734685444234218372671081754108931199463929362353722114981518212463201883130172245826385107910529425235796652346670643417131299431340911814585375299983750484144384 (-244024652108390165540757357/64462562500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3277954194785179402866106108267189361344369979088170906327778745169594241726633220893417440933431826675612321225153941618164479551850792968943159104453941517698573567812665108670191363311433889150947093017628936789890288131331415984955131361087744 (-7801175166228618235629/2062802000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3261771132132031186813326507748331664818021418638709720876748468306416793647529730552526391486067086184703633475946430848267450882008612335467176346901046903103556919480301992251009081014474174021828659019236106270000297069665689775307005681913986 (-968692069042388332932285129/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1939722351752358265757567633772222020176739635645058983859210628052737319151419851007884407893268745829246338773868675695386513802878511688182166643956732206893000036463082347446458388606916512612326301252009849708091441188439021452933967107190914 (-972202154469193673953537041/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2325867588499058555290676122206110055393124218914321226121112200096644636011132506169651461689925425124712213649904755942355591552770242168867265246733818221200674681257961114179177914362099575571827106207361955398110161663219699359265965472792847 (-1953706358631063342936921231/515700500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3291096017730582191159253586884693370010064927604412269471720452248324441199047088401052057395197395776366170961603869494477251230041656988077368457672326945654813333711200356889533212721337896666356244967091859396331095097780371486633952560300288 (-61087566079396866637251273/16115640625000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280484602074732496959909121949090260271855171953911861733748328371034042590035600449196086165696394933968198458852145501698445617418462646806884580200289248426528549809971258940883544851357888365117042403140196522542579631068416213412723612635403 (-1948499318234510890263176421/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2875603468977414321148422156958737635356060259696928388570444099763540863855167797966469350456415085636013306341407568879952519105864406200844453598976932676324834217712679985318670296942226128605298134139560490753328264237361878560007944679878917 (-977375245050895935796646907/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870900264068585724329789220738339105527134288462590193459057940491775228953760043151349563337365271982937308983483812323771397809936150575811681890296321220067325516089703175590193042052304772575856230315223686433705165759011983145154107236856070 (-97993105716563304728000469/25785025000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3216201895450799410363252500902502394322144590914548250888501213908999852533846889100711256816857444225784804685534068321434035690896758792565802155979194133780539819726255502833958123000092290286512485879369291275180181074745132932984984096833803 (-14924355823246672955450481/4028910156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303931033871277347811241765083764177298111654104677203211190262620833174235518763323465002820865805109742384676336207565863975469970564918672213678923582776595141705041531574802212736382606736039975833774805982992967573056400449107689839447298315 (-490606427158283213593079541/128925125000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (99813/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤198) (j : Fin n) :
    Fin 198 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough198 : ∀ j : Fin 6,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 6,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h198 : j.val<198
  · let offset : Fin 6 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough198 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 198 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3302780540912291560551614805724339812378940067378373857211777320564245759682447099994290407136368008527199953839264505789064888835213916627071624710775763559605457169459130490154073560462890658120975686155236989877807573593771679565319086305652992 (-245217800566871731158387543/64462562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217441989853726346941619037360709916808656989217956299128942257215430929539605593098471730935617230234845067447217766160139790278076533956745349523206025475866291678215038570808637736187390875976805473748514680570223278830295951936586682474377472 (-1911054124696235074725353487/515700500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 198 16 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300278238261696431361870375728039144135352479881099232013701590796402518719024041189658893252741521538647397567333972883744119322489326986418775882675045930488406089265972998255008588263622375838922141841744626422366426376401539054898989152022787 (-1960256072617201860615747201/515700500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3276195037133742932844704884482229830160517351993870260013605416684856612769196162527840501741115251869135039265753865519050032379522723017926298421563982027917636747301165837116250530622843603385615684552540106760577739891979308662099510129315969 (-486566174008912004669411469/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1353389282434592354998745023060642554062349749670997626195503548538862770638906774298422891051370114622475340835493968234054682226752193614061410603436268330281076171160487383006644774788761999937726492437575889404799072506085993879585205926707460 (-490108979776576319510298249/128925125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2866362877273080641577594777553077853932183630791869073801057416432278913131943947670085267431163502978774659667899342592075419430182260132435748073517199999902081376914234138976152735275649680007401457375395112744908005547323546940576391860269312 (-979545660066733576119721857/257850250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 198 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3251710348605521715266480181536497664546419591072196316844882790693188131961316190904738057582108431133670259129912481974655610474461711682509698806293927392549022333373890569549295052398005360317355713768437769939891398010279385970637494970437761 (-482852094071893528295062551/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279704236010633964896754707307763593750027800049431124411643916307702253333402081996130414933166674107552855566721380872597324568688582639343923599009194092593204819780292643532617066215071864287271594523857330983340932031339686728008356486439174 (-243504476772594583490283327/64462562500000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 198 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3090728852036975142704642161367475405573885060528131385907806536421097383583229413278856801000230996322969176153442349241185702020693474353648546906999773358130499897220368460443857223751848088727812179521091996588602107514890369763753121354133767 (-971498053663738911354751569/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2656299506951468067916442958905189481332480852653393210712814548857902797821432335732013370513851611094683032385333699567013611658653002967785919022968102862010134131087257426776198562775076427969970543267706400265374789042162222214108739772539009 (-1930509941635103237936481993/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1733186256878014178006268919148297528315748662047430932122512325594515454597233421537140523892433517398707022536442098644134823533004586080242421549335236311640209836312312570531083868194592869360026211073844674304032367573371271710873858649923849 (-1958252775576884556548857263/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411492901574550303492473049800719751334762901384441324819433441012680926687095938985906413535106811021686414489189037631656466097468774763327993753597804599533426017117376888498406638396526487658212846999157377205874062192930806511102682023846154 (-977556361576282788912786063/257850250000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3263229395632184712362175443418252905159465691432418871038319296955896011969019396884707954334861586941980767271922274093824084010665235222601271908250483712306728951531799844453383280913300331502478668219885842581418622079417066619579292480762123 (-484562576452614693975227997/128925125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3217802635665592630735359420827873999710958862789851279960351662181604195627215516471959362704854897811252821225937609078504858686652141286981341997537578968950037714878628546185209584393135626976298010559981845752410083914621672812495632191291521 (-955634158310537947212796959/257850250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3053699179948957777878591795866696997577062635450323889608546338720214041390297536700442899313365350684992635063156618056383020458713866771240578622696037578031581158762673256019242113009102781979610912575215051657767620069725796658670465544999041 (-1942568014205292143444803143/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2441851708764786302998822380838841618100462696687752761345943733312516706812482871995859103969586111588364372873034843760164216035800188752293139240143648841291783482887289190380309824624996857628545152926620010187256194957820245610077907477479553 (-60646154508880698451356027/16115640625000000000000000:ℚ) true))))

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 198 16 4 :=
  .split 2 true packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 198 16 4 :=
  .split 0 true packedTree2_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 198 16 4 :=
  .leaf (decodeClippedLeaf 16 2635729333599318701455033076089008844443581186132256433677219752585462897247229552592734685444234218372671081754108931199463929362353722114981518212463201883130172245826385107910529425235796652346670643417131299431340911814585375299983750484144384 (-244024652108390165540757357/64462562500000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3277954194785179402866106108267189361344369979088170906327778745169594241726633220893417440933431826675612321225153941618164479551850792968943159104453941517698573567812665108670191363311433889150947093017628936789890288131331415984955131361087744 (-7801175166228618235629/2062802000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3261771132132031186813326507748331664818021418638709720876748468306416793647529730552526391486067086184703633475946430848267450882008612335467176346901046903103556919480301992251009081014474174021828659019236106270000297069665689775307005681913986 (-968692069042388332932285129/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1939722351752358265757567633772222020176739635645058983859210628052737319151419851007884407893268745829246338773868675695386513802878511688182166643956732206893000036463082347446458388606916512612326301252009849708091441188439021452933967107190914 (-972202154469193673953537041/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2325867588499058555290676122206110055393124218914321226121112200096644636011132506169651461689925425124712213649904755942355591552770242168867265246733818221200674681257961114179177914362099575571827106207361955398110161663219699359265965472792847 (-1953706358631063342936921231/515700500000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 198 16 4 :=
  .leaf (decodeClippedLeaf 16 3291096017730582191159253586884693370010064927604412269471720452248324441199047088401052057395197395776366170961603869494477251230041656988077368457672326945654813333711200356889533212721337896666356244967091859396331095097780371486633952560300288 (-61087566079396866637251273/16115640625000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 198 16 4 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false packedTree9_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3280484602074732496959909121949090260271855171953911861733748328371034042590035600449196086165696394933968198458852145501698445617418462646806884580200289248426528549809971258940883544851357888365117042403140196522542579631068416213412723612635403 (-1948499318234510890263176421/515700500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2875603468977414321148422156958737635356060259696928388570444099763540863855167797966469350456415085636013306341407568879952519105864406200844453598976932676324834217712679985318670296942226128605298134139560490753328264237361878560007944679878917 (-977375245050895935796646907/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1870900264068585724329789220738339105527134288462590193459057940491775228953760043151349563337365271982937308983483812323771397809936150575811681890296321220067325516089703175590193042052304772575856230315223686433705165759011983145154107236856070 (-97993105716563304728000469/25785025000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3216201895450799410363252500902502394322144590914548250888501213908999852533846889100711256816857444225784804685534068321434035690896758792565802155979194133780539819726255502833958123000092290286512485879369291275180181074745132932984984096833803 (-14924355823246672955450481/4028910156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303931033871277347811241765083764177298111654104677203211190262620833174235518763323465002820865805109742384676336207565863975469970564918672213678923582776595141705041531574802212736382606736039975833774805982992967573056400449107689839447298315 (-490606427158283213593079541/128925125000000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 198 16 4 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 198 16 4 :=
  .split 0 true packedTree13_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 198 16 4 :=
  .split 1 true packedTree8_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree17OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show tree_packet1=packedTree18_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree18OK_packet1

private theorem numeric310Signed330TailsG0S4CompactSplitPartTbiGrouped4Support16 (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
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
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S4CompactSplitPartTaGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S4CompactSplitPartTbiGrouped4Support16⟩

#print axioms solution
