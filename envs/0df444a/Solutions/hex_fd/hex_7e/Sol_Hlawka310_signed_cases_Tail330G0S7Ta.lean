-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S7Ta
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:19:19.520971+00:00
-- url     : https://prove2.me/submissions/33e7e54d-6dd3-4819-a02a-057ff66bfbed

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

private def supportWords : Array ℕ := #[982414960062389918750625797221546706913322760237485791146484839120633409814780021839330291266640335169587529561454247461464203172183857501112186906197292445491136177228106071964499554500341725204065630533386661072135106966456755358437276515639876946047044148372059333099841906790950207382741066792411425283362277161348404536217197482655357337141652107004555425540555889536350443013836394266609831601268526640533214,
  434260207853098577597546487134069589889372194777618668868481124561151229437735954119158286075881680448649258991736988706677074948633541458151057370336788329426849350493882249708419591323022613577135895744917711314572509044325783273116135253855314976951558260763986289603509459590096539551024107852698113907089960912697446191891190344402242155875253457512580109329447162767986444285520693187767840670076248580519675,
  977040158986636104326127669171290716194948792449153219064701359863092370563053656005272545512016631732040700600552050292801827755056315049017698419155613553930929711021992650979668382528733205536724625820374506953177341939728243862283887208523328251234976916277453399795718934004028421063393161700178342383260396388493747506975965340948634620850774214718281873976861303495219977081729507632552385560565242377266047,
  1053667864341508076647971099577785213863519594202385554007848059401555443139578971301453551935643199381524993398145335006443999886471680828978941067271346891532435699178376086765581358828378452554877081839792286958803565950823295871107065563603818997644750067086916846906538243718293496089076266144544569465109130649126776315092358866211083804261670881995036430017482301144896207827751807299034689702938823264855219,
  481304750594715915988131618852168846518349813725002972111126585986768640900597273592469367618874420769330041450203139475858419838049975381536649805546275297124980417547481475607208363677739802737864086821662200824457107417593176636559486668626993026771172132785995950673945226121365335701398346240027978986157954351848276119372823002292286578961348628995410750006000882900613656015465597166521128992676894821103560,
  1038342006568011446849318788627206979984042522064704322852226790302907128004083855688526728505355240656945668065798772787060763480552468148802588106618990951412159518050142641986781720262022947934770190669319313040931639203869050995175978908668010372886436742008376955814174123582771327880429545519704799208079119999309170773158299225920817293564035510381402341261858917934987921091003801943201666208578530031670138,
  893573548591951561828332640194321776086565775595340430716434991861553729748350204856153116549687409459434197783733355538939335545013849468150983518530072845147443323205063535356484737369974338845280106688614728612222068189416877154088990341141263069158399464781604630543889954081966957526892820965605276366233403071868545419425925543163889989354184252216916486049607960901941306146414142492053533403474823824666037,
  540027165652990325564321331327384391729861258883005485810519319620659387688083718619025930451984677837351856878538378236771542832715979363178807252567637230169539262537791965923119946022773812337009086546660980785794218520434626952971996926518367470500536628394872038373237339584727088001095330848988777372114251909253093159637516550017301853134770573596313183441070816644353948701312707073019267944582695110220270,
  563203605015199872787737855871214695840994579714220674274404318945335626350884477704401020677912972444297602945231583177617804630842038879767777333519847460789433782613726321006707928334860646307281225693941628216809632015236571163696195861398487514836514611029049424414673500717121984032807187810798276763603828418478905650010473708616993730348212827256994429072520899222436385678836159996194372480912100539946356,
  791209495201404533332707523347053087672457150318944396929028101439611112153220042812882607691568519956450856612880467207470994537605805083943742152929171446302748167400617549701481189859391376406800483127824462859744998679923096109684886429294956774280376498600178615082986417071960004065642351211147883435179422970583060499292972381345495530385044770509417820682587447768289534118817536961147481492398689621765356,
  695292095106160263391967144793403855395375506494143822274886240689957512495904145293884249169853558077176778196817724669774151495736430277282208638462361419873373945818591745556871968193177764037843715955832960003031152748463450577669171444418260967306539503540268996426040528533845675254031737575914234570460782255008720487547427182261755795458127434403220874209638843026878883007809536731597296724602789849151373,
  847532730457276044100247436782698391780957484025567005447382659851420738611599493152953295495937640726295837067298080930895105579841665098003310633235508473339485153263193876224600077941399635491102442351794897495032304618527220059955269796148094240453022481699259302337989590462248620936460428191878688728030003050130219958857556647915089299489411445204194591798370598648231010344092225979435767351190963006026817,
  1043988587920758371056526125083661874793288315527087254831997107914001235207764037998106793393513559684193850789004235997314852869050787003991752564752213077718913338485253955003328742678715155722198120149572282644174186500393567578590081219006108309256839364223604281272939760358853650196411933594734018979833194833243834601607357092915619991574850033763810469242386418808702297414579657588485431618311570940606416,
  698474249321869869104305840989826628506575893719777794536216005368023838379245816182709943259381964627544901660402861156188376126071346643862031629887538184603337036933186316093226343672709213452416218563311224539168823499423975789725150773391559161179593965260693447591622137965940258842151280315466687301638122249284881629878491366034794705956766232007752352892860405780998181483439070885461278080040514242813753,
  778661494773042508021099750600690122322348268398779643846286389756283711878814114588625188790329706492838339201883850950053568586757353831058278678115152413642854508216993104994090426146914819698721111632689609961737072644697909874227873912149803588378690140759853837333154543757478864748323781184910974355896809798690994113946534862509648477018755038440560228656366617610675406088476449535588736217073219603632142,
  80076539578926729991255196601907779064540886697400458481644608472432778949025852661732522977570911869380287068480775399373771624959219413043330558304912850894717958873148795062226701788257975704817453903795938097528274512206200397124298009536529514892498042898621746758252187960587904709200989796532067586987107390218783863334528644406417402785333209259137861552]

private def model : ClippedChartReplay 64 254 18 4 where
  core := ⟨⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100609D32000N64 (by decide) (100609/68609:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(327651/20000000:ℚ),(327651/20000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(194660447123/200000000000:ℚ),(12317361/100000000:ℚ),(1624093/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(436113/6250000:ℚ),(327651/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1216627794579/1250000000000:ℚ),(6920241/100000000:ℚ),(12317361/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000005391/10000000000000:ℚ),(436113/6250000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(42462283/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(200000000123/200000000000:ℚ),(327651/20000000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1216627794579/1250000000000:ℚ),(12317361/100000000:ℚ),(6920241/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8755114964043/10000000000000:ℚ),(31875509/100000000:ℚ),(6508211/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167098954799/10000000000000:ℚ),(1657783/3125000:ℚ),(698917/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776264043/10000000000000:ℚ),(6508211/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8225776255391/10000000000000:ℚ),(23446683/100000000:ℚ),(42462283/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152955282707/10000000000000:ℚ),(187761/625000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5818290103449/10000000000000:ℚ),(50728549/100000000:ℚ),(18024137/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6635785582707/10000000000000:ℚ),(20192577/50000000:ℚ),(20192577/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(4944009/20000000:ℚ),(436113/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(436113/6250000:ℚ),(4944009/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000015349/5000000000000:ℚ),(4944009/20000000:ℚ),(4944009/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(64538465889/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(64538465889/5000000000000:ℚ),(64538465889/5000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2027382413401/5000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(2027382413401/5000000000000:ℚ),(2027382413401/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22722405839/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22722405839/200000000000:ℚ),(22722405839/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 254 18 4 :=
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
  (.leaf (decodeClippedLeaf 16 3328720784059802750424456775164667177603765935927911646614487952170661180189671849587435390049035611033653760324820411250698715738918823732196811853827268363902923068012593209929721433397593093165216719522256279731227414268545035064485968062828800 (-79559028876937438677/20751400000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322745591954657487856337947765383796207158652222650418038804781176131335824896497891069327704919903111511404669691947405928543114195283215732020077810175663599914249040061881800247622191632983177026178346512693023418569946001776417867076547236096 (-3970810808013455869371/1037570000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328783400882836729952255995341829594740903543030430523757173748481007623255620925246449109458221294054433957176051726665360495487457479318610003789824942296317190612263564140790839989719313530410261582096348998360403192059317691774837760122016000 (-795605242900285582074639/207514000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3328702056316141654220438711825904981299817975074380695918757957412304479905679013025721167791161409549373396179714475452760635891713008938327677153828081540998638518113371916104591830379542941343065078609830116910811079556267516160964922786992256 (-3977929013845745257611/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323149345437954580781705594684296505662398381088537746394131065729120756269208467630047282599972651843886069981566613859673102361904942668882300265177853908361266749268652417267096173279078214618632727273612400296293886398194983721966529732792577 (-397129340214599884569987/103757000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328759593987556838592256876964067708118812137151879462106721442080769284614352549134403169272815553644120729412952549211605704749206494504173246685176555871055793712345000073863504998037686386597707399326129897827210949661787301785186661808365696 (-795599562790474163127987/207514000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313925944708331138542565515274902331139326614796993604149543585932108132246713531227508013136538471632424825106592832122806649633992629244826235108416381878800659208731024236779412636795819852839892616701076967044255451592308740100351044480782594 (-4950338678834500689850899/1296962500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3334496534811382895118932996566407510255689815905917150051869296576337835521902792417554645843736267639178359602506539759930086533243270501842899976166402518420046513761494450373088405406213392518294000358110302896418793661366721224016655893254402 (-19924268276731310490716079/5187850000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3329233101153085045131819056060099303460316542262251745286926451270360887894622103810859059799241641060477015837521840427729995766375094742245460270428354175460533816971648962827910601162104831305283546908301974449564262145572467851592925383118978 (-9946409068357045610271027/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322814980979849591243990010466182420458613357008786641540755049994582783139693606127021427703103697663739269696710329607994459617074067071069764621521762639894651773099237368935328474754186280302585884072378165782385680419378200115368053100355714 (-19854468936016045153826079/5187850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324307548288628584806929984531666532638764258921143103191038987431879873559963661747994374216040843172245456856044225286332719917700293577271479330319830526452000724528883398474280524924233042042104526900387467708659127228627412283658681980137602 (-4965846763553948177200899/1296962500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319430833420506354600417626141949026213725933882510992124168228907274476950822448663431279802022312052470726654669599224837633199293878588963074946108856493506996864924443287047443397348516274077878307384217789185402786397878434286238971470926083 (-793369917172150118841387/207514000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3303631337878837256316339675396612566412955141536442343641979241633245974828001367926584574925827548037126446258289717977331787263253450770758181759695541920402823905709943131837053823256455948388273516095118758084055041796819840247949624829464706 (-19739842557029820992711079/5187850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320283010874414895865718786280522306939577346656528188445823803240647732852005043057343956296049791193028321903035672714332449447708187371127033212926419919441248347701983438853085204272466440988239923739352363494735860882880013165297126577164418 (-3967867950513595116831/1037570000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3334135237826232109132201388511556909034752338528712647197908316881216520425997195402861435978352757922723287267743585293773533008691451212626849414643410142697819455935896733522356076750341761122340529171129099322600068050717803649639664019427588 (-39844219176739813191542079/10375700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3332269157521487426411431663824238950066277040704656708279121980881253384587630624770619635979340375414285359683260263808106671783052182456466856990494420253335976145472190315014967446959988237650601138458888453995410764945291781093831355271074052 (-497773983835908532431/129696250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294423513214177163179366143858830564974893310593291682986033313967628922844836486065119342415699644084469555327170083987636905793579469636778905797969987913718184762485354014782889035383355639476762250896467012431808836449764046899783281529122945 (-39369649097162215127466267/10375700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301922841508931086104770297723449262188851397970415581267424607567301919111907934023418668989272302360941451494963983731597289476526115326134054678634085552615834725717430089569090690873326789598074496366249070909742434460608360293942158998503553 (-39459268346548825593086541/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2588612075692402871476271749965467759665494373588916064288281777052239198266723397893425578837720771892908208124606167856575053460425203561243244454005932752310684301376367381689033424192649437654973908730675736377120875988256637408357760851890439 (-39775037708791531130807223/10375700000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261139285670653340834148773599963309781243026622127001504111557464217730077523169787405146506691140724032663963027264145133404203317318361452374082083442023926038814974469699062280005866380863202268226759083138470073226635272836799162045019836546 (-1558875528712769853298383/415028000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251877882468147697516272490236232320984493582785963644939865123757932639980210959581448693834982534787945222520866053429057451780908921541518007316066011971382421097240395394608128080903341787138155299410163466480992743780690776305671100515868801 (-3886121145348692048871/1037570000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3275233592802701888853384412686244927557482254007724210130762743381151110174926497469177997930225614963654256587768161404453899925256457081798807355494960040487154771987185001157531797661470181997454507442932229099135917020876028941709582237319297 (-19570160301392618494690827/5187850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429987644085085282324178025328690115813566937752798253822899533633127647418245187877704708440642570974888809190162721241859804272085469495587277794967299651022712666061331499595360198828336821502293746328384125609473616782124217463714731321786497 (-198578963384567476703928117/51878500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3316761179235804914702123240137771429454796635612804898234320625167688577184120984488985973289321811416190398211488471686167642875968628538585631604072448674648904522456708061612189802060569497963042171623937811090298482602141283246508287271489796 (-39636592403792701353152079/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266480417325252974208093521510312750199358515142974363969034294014040286602395817595415741330619866644640875363151068919132420802073258662379748584405681459765190862525447039440283734449614560590534507003969307553667146733328954344060636922560641 (-97761183472936609049735997/25939250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268892285030101962848738295557160298808232715872076843603573777215578171561045011163570790623539002080638769420145911801206303078001919883137008483970352554604367560536015965916462156853165826178114189254105374590298069224014575801159300961652996 (-19532269907677506028341267/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3322042637370616899833818766884231694409326258516315005922745072459844467497065252181835933826962484740161523131636753804501676224552228180204308209615356423223089282633503506006494184575010185781120319040667730628786042496802176678679869354447108 (-198498547223589151091003439/51878500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3258698557965837021464004017693874855730577417005782177764738806779412221776518089237113919117675871285604317911219529982826402820050571662841944676459119982438035180747534313460022375648643618618696085286735183772728740123413569336760745312092289 (-12169600378423871007179277/3242406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2804620684148074996244481071267762197536810291924499894730117553417606984302734160409113749123522381822124758535466065096763140324209906757440849814308673219211922583718870709346632760294411506829488891228937897807639446514304908849780893524119815 (-199357342197838507435314873/51878500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251100615988884211887997624766636538436941929593741939300681975820761374565734096651139841044739615341776420624413761145650026502846599719758025180102133131600962590028562630507243358313256610197071024856970498205299839287442242537026650800554113 (-38851922956371202186986267/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291422579458654788892678865804496585654267241906336977358530119580258686325109744336635046706095696976431817075971607941030577116411666367633723420895450398833834329133921956912496794158499284834154160131374816461514683407907097416154496009769089 (-198433596267948553346840397/51878500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3298187893877782857839656516596337992050822874909347237968997707766861150698736388396716129454762786689906870923058543681517221662409869045115088778084659141637071481589585320127803358153273055051419159675694866738681643482109160549558349579800836 (-9853658409727127327078577/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217775364528438792081580526593923897804404852963669378182645546919892830777433280858173153103112717253252687223970454443997081793014877623584630823154563565794335627705023113170948672417191555216834623411796235611440520089939722532270374151684225 (-38453673114678651201031491/10375700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245104638432498960394036969930817216216822120331929871828259168993384668844158430024817811158179215167921396604037088060196883004495306264798855327960339174792964581465520164848617992299464812943964555585822003358900611976093192724025502643363969 (-38780267904688550569416117/10375700000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3335639604394925483692193061160308004278318768594787742167098797511006629608843526059556021761893564961277198798647098997941518932162757458143054425947656950257696118537255677835435128402355901634861725274555072080399064757328047044779129819496577 (-39862196350893414477662817/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119428793610962531506965419141898028732748779658722146670012024746865050771912188438347370956381350379342459519934426906833992210164198213664467051503137871244958121906411755030957993479157994442271536020012671033431434179862145435617771848974465 (-198266226003740084858963073/51878500000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (10041/3200:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤254) (j : Fin n) :
    Fin 254 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough254 : ∀ j : Fin 30,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
  have packed : ∀ j : Fin 30,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP100609D32000N64 (100609/68609:ℚ) := by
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
  by_cases h254 : j.val<254
  · let offset : Fin 30 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough254 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 254 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3328720784059802750424456775164667177603765935927911646614487952170661180189671849587435390049035611033653760324820411250698715738918823732196811853827268363902923068012593209929721433397593093165216719522256279731227414268545035064485968062828800 (-79559028876937438677/20751400000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322745591954657487856337947765383796207158652222650418038804781176131335824896497891069327704919903111511404669691947405928543114195283215732020077810175663599914249040061881800247622191632983177026178346512693023418569946001776417867076547236096 (-3970810808013455869371/1037570000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328783400882836729952255995341829594740903543030430523757173748481007623255620925246449109458221294054433957176051726665360495487457479318610003789824942296317190612263564140790839989719313530410261582096348998360403192059317691774837760122016000 (-795605242900285582074639/207514000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 254 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3328702056316141654220438711825904981299817975074380695918757957412304479905679013025721167791161409549373396179714475452760635891713008938327677153828081540998638518113371916104591830379542941343065078609830116910811079556267516160964922786992256 (-3977929013845745257611/1037570000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323149345437954580781705594684296505662398381088537746394131065729120756269208467630047282599972651843886069981566613859673102361904942668882300265177853908361266749268652417267096173279078214618632727273612400296293886398194983721966529732792577 (-397129340214599884569987/103757000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328759593987556838592256876964067708118812137151879462106721442080769284614352549134403169272815553644120729412952549211605704749206494504173246685176555871055793712345000073863504998037686386597707399326129897827210949661787301785186661808365696 (-795599562790474163127987/207514000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 254 18 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 254 18 4 :=
  .leaf (decodeClippedLeaf 16 3313925944708331138542565515274902331139326614796993604149543585932108132246713531227508013136538471632424825106592832122806649633992629244826235108416381878800659208731024236779412636795819852839892616701076967044255451592308740100351044480782594 (-4950338678834500689850899/1296962500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 254 18 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 254 18 4 :=
  .leaf (decodeClippedLeaf 16 3334496534811382895118932996566407510255689815905917150051869296576337835521902792417554645843736267639178359602506539759930086533243270501842899976166402518420046513761494450373088405406213392518294000358110302896418793661366721224016655893254402 (-19924268276731310490716079/5187850000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 254 18 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 254 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3329233101153085045131819056060099303460316542262251745286926451270360887894622103810859059799241641060477015837521840427729995766375094742245460270428354175460533816971648962827910601162104831305283546908301974449564262145572467851592925383118978 (-9946409068357045610271027/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3322814980979849591243990010466182420458613357008786641540755049994582783139693606127021427703103697663739269696710329607994459617074067071069764621521762639894651773099237368935328474754186280302585884072378165782385680419378200115368053100355714 (-19854468936016045153826079/5187850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324307548288628584806929984531666532638764258921143103191038987431879873559963661747994374216040843172245456856044225286332719917700293577271479330319830526452000724528883398474280524924233042042104526900387467708659127228627412283658681980137602 (-4965846763553948177200899/1296962500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3319430833420506354600417626141949026213725933882510992124168228907274476950822448663431279802022312052470726654669599224837633199293878588963074946108856493506996864924443287047443397348516274077878307384217789185402786397878434286238971470926083 (-793369917172150118841387/207514000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 254 18 4 :=
  .leaf (decodeClippedLeaf 16 3303631337878837256316339675396612566412955141536442343641979241633245974828001367926584574925827548037126446258289717977331787263253450770758181759695541920402823905709943131837053823256455948388273516095118758084055041796819840247949624829464706 (-19739842557029820992711079/5187850000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 254 18 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 254 18 4 :=
  .leaf (decodeClippedLeaf 16 3320283010874414895865718786280522306939577346656528188445823803240647732852005043057343956296049791193028321903035672714332449447708187371127033212926419919441248347701983438853085204272466440988239923739352363494735860882880013165297126577164418 (-3967867950513595116831/1037570000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 254 18 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 254 18 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 254 18 4 :=
  .leaf (decodeClippedLeaf 16 3334135237826232109132201388511556909034752338528712647197908316881216520425997195402861435978352757922723287267743585293773533008691451212626849414643410142697819455935896733522356076750341761122340529171129099322600068050717803649639664019427588 (-39844219176739813191542079/10375700000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 254 18 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 254 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3332269157521487426411431663824238950066277040704656708279121980881253384587630624770619635979340375414285359683260263808106671783052182456466856990494420253335976145472190315014967446959988237650601138458888453995410764945291781093831355271074052 (-497773983835908532431/129696250000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3294423513214177163179366143858830564974893310593291682986033313967628922844836486065119342415699644084469555327170083987636905793579469636778905797969987913718184762485354014782889035383355639476762250896467012431808836449764046899783281529122945 (-39369649097162215127466267/10375700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301922841508931086104770297723449262188851397970415581267424607567301919111907934023418668989272302360941451494963983731597289476526115326134054678634085552615834725717430089569090690873326789598074496366249070909742434460608360293942158998503553 (-39459268346548825593086541/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2588612075692402871476271749965467759665494373588916064288281777052239198266723397893425578837720771892908208124606167856575053460425203561243244454005932752310684301376367381689033424192649437654973908730675736377120875988256637408357760851890439 (-39775037708791531130807223/10375700000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 254 18 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 254 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261139285670653340834148773599963309781243026622127001504111557464217730077523169787405146506691140724032663963027264145133404203317318361452374082083442023926038814974469699062280005866380863202268226759083138470073226635272836799162045019836546 (-1558875528712769853298383/415028000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251877882468147697516272490236232320984493582785963644939865123757932639980210959581448693834982534787945222520866053429057451780908921541518007316066011971382421097240395394608128080903341787138155299410163466480992743780690776305671100515868801 (-3886121145348692048871/1037570000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3275233592802701888853384412686244927557482254007724210130762743381151110174926497469177997930225614963654256587768161404453899925256457081798807355494960040487154771987185001157531797661470181997454507442932229099135917020876028941709582237319297 (-19570160301392618494690827/5187850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2429987644085085282324178025328690115813566937752798253822899533633127647418245187877704708440642570974888809190162721241859804272085469495587277794967299651022712666061331499595360198828336821502293746328384125609473616782124217463714731321786497 (-198578963384567476703928117/51878500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 254 18 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 254 18 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3316761179235804914702123240137771429454796635612804898234320625167688577184120984488985973289321811416190398211488471686167642875968628538585631604072448674648904522456708061612189802060569497963042171623937811090298482602141283246508287271489796 (-39636592403792701353152079/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3266480417325252974208093521510312750199358515142974363969034294014040286602395817595415741330619866644640875363151068919132420802073258662379748584405681459765190862525447039440283734449614560590534507003969307553667146733328954344060636922560641 (-97761183472936609049735997/25939250000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 254 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3268892285030101962848738295557160298808232715872076843603573777215578171561045011163570790623539002080638769420145911801206303078001919883137008483970352554604367560536015965916462156853165826178114189254105374590298069224014575801159300961652996 (-19532269907677506028341267/5187850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3322042637370616899833818766884231694409326258516315005922745072459844467497065252181835933826962484740161523131636753804501676224552228180204308209615356423223089282633503506006494184575010185781120319040667730628786042496802176678679869354447108 (-198498547223589151091003439/51878500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3258698557965837021464004017693874855730577417005782177764738806779412221776518089237113919117675871285604317911219529982826402820050571662841944676459119982438035180747534313460022375648643618618696085286735183772728740123413569336760745312092289 (-12169600378423871007179277/3242406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2804620684148074996244481071267762197536810291924499894730117553417606984302734160409113749123522381822124758535466065096763140324209906757440849814308673219211922583718870709346632760294411506829488891228937897807639446514304908849780893524119815 (-199357342197838507435314873/51878500000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 254 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3251100615988884211887997624766636538436941929593741939300681975820761374565734096651139841044739615341776420624413761145650026502846599719758025180102133131600962590028562630507243358313256610197071024856970498205299839287442242537026650800554113 (-38851922956371202186986267/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291422579458654788892678865804496585654267241906336977358530119580258686325109744336635046706095696976431817075971607941030577116411666367633723420895450398833834329133921956912496794158499284834154160131374816461514683407907097416154496009769089 (-198433596267948553346840397/51878500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 254 18 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 254 18 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 254 18 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 254 18 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3298187893877782857839656516596337992050822874909347237968997707766861150698736388396716129454762786689906870923058543681517221662409869045115088778084659141637071481589585320127803358153273055051419159675694866738681643482109160549558349579800836 (-9853658409727127327078577/2593925000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3217775364528438792081580526593923897804404852963669378182645546919892830777433280858173153103112717253252687223970454443997081793014877623584630823154563565794335627705023113170948672417191555216834623411796235611440520089939722532270374151684225 (-38453673114678651201031491/10375700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245104638432498960394036969930817216216822120331929871828259168993384668844158430024817811158179215167921396604037088060196883004495306264798855327960339174792964581465520164848617992299464812943964555585822003358900611976093192724025502643363969 (-38780267904688550569416117/10375700000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 254 18 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3335639604394925483692193061160308004278318768594787742167098797511006629608843526059556021761893564961277198798647098997941518932162757458143054425947656950257696118537255677835435128402355901634861725274555072080399064757328047044779129819496577 (-39862196350893414477662817/10375700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3119428793610962531506965419141898028732748779658722146670012024746865050771912188438347370956381350379342459519934426906833992210164198213664467051503137871244958121906411755030957993479157994442271536020012671033431434179862145435617771848974465 (-198266226003740084858963073/51878500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 254 18 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 254 18 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show tree=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S7CompactSplitPartTaGrouped4Support16 (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(10041/3200 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (10041/3200:ℚ) (100609/32000:ℚ) (100609/68609:ℚ) supportGrid310SharedP100609D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100609D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (10041/3200 : ℝ)≤p) (hU : p≤(100609/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(11833673133/10375700000:ℚ),(123167465733/51878500000:ℚ),(877/1250:ℚ),(1236002265349/5000000000000:ℚ),(215047520363/1250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S7CompactSplitPartTaGrouped4Support16

#print axioms solution
