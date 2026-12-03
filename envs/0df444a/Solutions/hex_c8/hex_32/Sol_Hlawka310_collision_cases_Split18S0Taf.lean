-- Prove2me | solution 1 for Hlawka310.collision_cases_Split18S0Taf
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:45:21.898222+00:00
-- url     : https://prove2.me/submissions/93a9aace-c09b-4246-aeed-46c9a698060e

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords : Array ℕ := #[656207387909491762602059460930613390954564782365200343485470547300896499124118721354407225327599843848112051497043398144938011951059163414333748220241529002226204236355313400243040963043582452189731178561751962825157280300688901433854129873087169245635528284604697762919640138827005314811881270194175001673674811211426538664684326682155638790874270750589299704992966818190037274147728870234287929117318203380117850,
  626695012821033846561678323331367980673027064069999851931236926838832448825720644440510192424122016145191744932296497027004708073456275183344794388063768397854748118097034511792378818291804772612323577013605746667060514644540319143110119712160631859864748089276537695714018803900634076246307817298897506584201426327365015282757240698622722178955578717300215076720860487528551010951545492615703993331651407275919415,
  696192998881304569894581843567064401183486000545061820497607354526305899248074369495683944961238820169221843148846927471688650791348958430068785564566005750970577765261578294105882307742444462338765895737029673040366706475886232647101690894889185732843699602582659870695944363745288395322826959189663348849240103314900237731627799000301306425011233289770446342326708661678262741819993903196404902505219937355506986,
  726316436578841344296028921505865882698083338871897043234792565243561137391456463400863684042924888443530112596018257476500407576485957809806487983454146414525628101226760391764225708287532568269768999292385247328053754285513475377600949752497685784635147268545072543690710295076098767687841735416492122228862469142187585375116305105505313097196177808859082057087982759569486577920546022342474378418038753458628814,
  755019451079909160542672017290265890445940377667340608654728569995401428717713547970609952030259849135418254721252554365703058992119209647053499816596738123807435070982029612282103632686191193321763123886095503938131585328346457514909030260231897028187970574566197041187586802402603944517689796730921228495753725337372714664204601230299501098078075829339167753948516074863714163273006430627931496421004100542710811,
  666823857964951862440539518113910867116964974956826474366423611205000715308911210006618157297853252238658779944295658477264383893870925615764262805157917154034208856497764031942899183119324215442454935701242702652379175286042391010618442213841408874839718074132897404832173801789529828771829720287389111760960905938922294017581941237092761238673009981661857151543711562257311459111070862586933805661467014024990008,
  785156823959095266822484675729822058522656012501479300278425370704135058676631403112951240968502015630405073191537648349314932391780905112835425657015302532060177141495225617887745023092740973299529057450422262662820265789445682191104406717034613178440879335566566328354641029326198507368633724982332943296323670751114390622950687777489427603340129666449320216386772318931434908135727485364385493956003388636851534,
  1898728023362128713491382350928690742215322376661530777181535579748132887204854488567768215485087196558611260003918763137915356303335152149379820827114061230173043416258695637718104900980951135165518190000061784537920006629733735254698357817681016345383942813241353379401490899525534608207227122660414805258398148926689409870251070193858]

private def model : ClippedChartReplay 64 125 21 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 125 21 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2219863688601086376691496915372910882986346593729731478546813266428549643310695357378527145990147592126586204359863160939820671380905609735823189900122286462531329513373804420585092488638470380281621413265484526188909253219189643347233726993510529 (-185879632037338465629/50000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 583868431248524783490522056003545909107297547729960953413902074606859859781695124847895275592484628151047765923854490547820010818698391470177686860534336129251926948870876828313579638025285326401574443401023775911284522412405205906141032594637059 (-4686661177237435293/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 326584344608561198877556824885041396243155732307515954652231659964699952670508968257372452307206105333859998020510960669860294729337926811256915638834199518351006814818656948247331637608327796281446377351159735452154752578119030164921959181746437 (-1882625358008315790009/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 612584157262927157657357018512191023335879163081755477405487795114223394242106989804372121663728295116796313899188839857510560282849677962583591318979674835927914866277036520613533733203204536701535772914948501806172847414230295500751148510953730 (-938823869896975570713/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1775797838454293501490220937866157437516208838165420136658489802423409893032460672100309259910285505691738922583072187799287934869317326355182305446018502511023053456585870173401123924625078087561532160797161385978699007431313948703570572723785857 (-1863239791262337076953/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 947215961071590307515832335405690364287838813135786754988961504919758315380553315060683445982872811024042158183054278401019408466925066665377198248253850910251663190621214934343697184297220154069141859555395445729585265491349014177683857101701250 (-93559306940884199709/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 463327244056550507086127632953663849812364151383414694908843906543870553627711700402481856423361286033785184782051095324195991801301554675154706143741445919047174302421915616441580045850296279211003900278147809864567980503237253092992245126160643 (-1882612021180242919209/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1002278106081419998082319860292269383118362602727640621227021369389710606294660091728469613257464222756110874545262911756126990718764656016732773890640926859016486789557987701927003266845192541152033080295890697005434148405363277152818174483996930 (-23498432613185981553/6250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1303783839313888696597856845413796316543552591527865005287813945929964050573169663647085921286925169928489087690253734537768341769563026962548404306816280790404013922944762890260109156501044031905841893812401463875505136551166552795782509595738242 (-1873730180312563960599/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2163942724169847562158056974873939004924178249490833494577448024189252956141943914100132057259773142106812813179946758895867044648387976925622254775300617859776283320092291565260731898863352953072712730882822066829052047419984873364057772761337985 (-941038187196167760507/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3051834922929408390863716077886114837664354874240255701019927887360124101796533464568695862578936908093445026355738617706675669979087573746646668653232362045719556431053086705511622885166322953316151489999719814495907370793430793764203897469751425 (-927043660293909172893/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2901438690897607874454733652073299494580705301010498967099853227773733079488730331262706231320249265836171613645221698314681990705055155902550478175295378253004667417078262958171883045577061251288897979763849200041200307325024616661220100312842501 (-117017590333479157269/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1653930836408226079354530529402265279410311963782855550373660284602684962988984699427025314164888977262950873815982450703411085806897576193770295601858747589071933249011752775997323946146701731655719150207409922350768133915690695669388655357833345 (-940916238192834906861/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2613962433984986520267663912626282559436108965319218687435019787282340174013361108169534448811449138317691495419426679112415831944585651298982220051168674823276504167487016736041735705622842568394655315743811564115458739074393765466468784257138946 (-930949382839203356403/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 866463102516856300151831819755378913368276539430163424922319221335533157505184845240235434563588449089562186157415091430206085617262567770361632563610357329526249033923499864311448012837994303848039510098285224694292638760914023485686795542548610 (-470543874251482826943/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 828587973083225421430409119109517660092869349788224039014849575630054124810001622620334417015287504591395547401484146892607826719746855779215816569639026053518385542809908825983541795800648056512710824451452194988571392002709730786954994103836801 (-58093915894510395753/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1252213545924653049975295069086581371807062821399869980083173783754100686698638529713800062215765157408217766183180537283082636441801916527735109690276902084453179280696652339182215395879360224667436444413970047407912212245087890739957305835221253 (-938448783695260999437/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 552087372114850175470258238722117937524826997334379782932797243733086479433599114739826047357013281882737837014947275615110868313138748246363032966239087406314195100073774470965591060671282444566930774102744300301421448155493022724648871073194113 (-4687028008635589161/1250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1043070517876366571639119160748781727242242719480366453574475977396023916084466882125442919444736200223591868760400015576951260899112853761519115621469894190393186108854457715255126263984790584781808491702687459303015275034140487563603661750870274 (-18691386116724220209/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 563303779845827078447398743093917359422419206550444303178682113343657066344772057745054725303244240911437469205302880900625233436274838001522740728230668599956046383991744422653141598497586420531551171322005462436063680490608256245926647082987650 (-1881441195621602647077/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3227794889715644985405238547240339459817417850083703542740587388071285570805375090133247520659871182162098160304934541490159653613099868697723019105959853843130203604670609404829886068834068648029088783949100383248292193113880551436392383914262657 (-116987903325127251939/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2327876666457071374143093859996371849522780958552039512575410508315771887534284071027214839857624216491936769218133942294553218775588809152718499564850697609170649408521987818505505448810423047986333729834756463132173688020381671092773931311857922 (-934732075939978380813/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1204265260672108626733423718157134204857104606635123918387058941088782231622634741079524201405576984364031842999546502665280260963833464525637200067003698356283205439153805804286742955214254132947640716985151347685413089191367837822536938216689922 (-1869716776222112196513/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2165818363698408943066716488777784407887100603875633500633337298770395061948378782300043914103120766574257454251466977817376092447893405582841102175519304168421932379213475725245508109485923749222561199430457023141836578373104144510420555466420482 (-375688014975395113119/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1917821518816878282961835247254985394056116225871321339236050638263561878942749523069925271813469917523271979263974071571877688898813976846203170092927646156470755012296816165926977662499551517670509018488751228929441367077979087337874436934451330 (-470128262368367386647/125000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤125) (j : Fin n) :
    Fin 125 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem supportThrough125 : ∀ j : Fin 61,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h125 : j.val<125
  · let offset : Fin 61 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough125 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 125 21 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2219863688601086376691496915372910882986346593729731478546813266428549643310695357378527145990147592126586204359863160939820671380905609735823189900122286462531329513373804420585092488638470380281621413265484526188909253219189643347233726993510529 (-185879632037338465629/50000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 583868431248524783490522056003545909107297547729960953413902074606859859781695124847895275592484628151047765923854490547820010818698391470177686860534336129251926948870876828313579638025285326401574443401023775911284522412405205906141032594637059 (-4686661177237435293/1250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 326584344608561198877556824885041396243155732307515954652231659964699952670508968257372452307206105333859998020510960669860294729337926811256915638834199518351006814818656948247331637608327796281446377351159735452154752578119030164921959181746437 (-1882625358008315790009/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 612584157262927157657357018512191023335879163081755477405487795114223394242106989804372121663728295116796313899188839857510560282849677962583591318979674835927914866277036520613533733203204536701535772914948501806172847414230295500751148510953730 (-938823869896975570713/250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 125 21 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1775797838454293501490220937866157437516208838165420136658489802423409893032460672100309259910285505691738922583072187799287934869317326355182305446018502511023053456585870173401123924625078087561532160797161385978699007431313948703570572723785857 (-1863239791262337076953/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 947215961071590307515832335405690364287838813135786754988961504919758315380553315060683445982872811024042158183054278401019408466925066665377198248253850910251663190621214934343697184297220154069141859555395445729585265491349014177683857101701250 (-93559306940884199709/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 463327244056550507086127632953663849812364151383414694908843906543870553627711700402481856423361286033785184782051095324195991801301554675154706143741445919047174302421915616441580045850296279211003900278147809864567980503237253092992245126160643 (-1882612021180242919209/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1002278106081419998082319860292269383118362602727640621227021369389710606294660091728469613257464222756110874545262911756126990718764656016732773890640926859016486789557987701927003266845192541152033080295890697005434148405363277152818174483996930 (-23498432613185981553/6250000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 125 21 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 125 21 4 :=
  .leaf (decodeClippedLeaf 16 1303783839313888696597856845413796316543552591527865005287813945929964050573169663647085921286925169928489087690253734537768341769563026962548404306816280790404013922944762890260109156501044031905841893812401463875505136551166552795782509595738242 (-1873730180312563960599/500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 125 21 4 :=
  .split 0 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 125 21 4 :=
  .leaf (decodeClippedLeaf 16 2163942724169847562158056974873939004924178249490833494577448024189252956141943914100132057259773142106812813179946758895867044648387976925622254775300617859776283320092291565260731898863352953072712730882822066829052047419984873364057772761337985 (-941038187196167760507/250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 125 21 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 125 21 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3051834922929408390863716077886114837664354874240255701019927887360124101796533464568695862578936908093445026355738617706675669979087573746646668653232362045719556431053086705511622885166322953316151489999719814495907370793430793764203897469751425 (-927043660293909172893/250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2901438690897607874454733652073299494580705301010498967099853227773733079488730331262706231320249265836171613645221698314681990705055155902550478175295378253004667417078262958171883045577061251288897979763849200041200307325024616661220100312842501 (-117017590333479157269/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1653930836408226079354530529402265279410311963782855550373660284602684962988984699427025314164888977262950873815982450703411085806897576193770295601858747589071933249011752775997323946146701731655719150207409922350768133915690695669388655357833345 (-940916238192834906861/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2613962433984986520267663912626282559436108965319218687435019787282340174013361108169534448811449138317691495419426679112415831944585651298982220051168674823276504167487016736041735705622842568394655315743811564115458739074393765466468784257138946 (-930949382839203356403/250000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 125 21 4 :=
  .leaf (decodeClippedLeaf 16 866463102516856300151831819755378913368276539430163424922319221335533157505184845240235434563588449089562186157415091430206085617262567770361632563610357329526249033923499864311448012837994303848039510098285224694292638760914023485686795542548610 (-470543874251482826943/125000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 125 21 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 125 21 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 828587973083225421430409119109517660092869349788224039014849575630054124810001622620334417015287504591395547401484146892607826719746855779215816569639026053518385542809908825983541795800648056512710824451452194988571392002709730786954994103836801 (-58093915894510395753/15625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1252213545924653049975295069086581371807062821399869980083173783754100686698638529713800062215765157408217766183180537283082636441801916527735109690276902084453179280696652339182215395879360224667436444413970047407912212245087890739957305835221253 (-938448783695260999437/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 552087372114850175470258238722117937524826997334379782932797243733086479433599114739826047357013281882737837014947275615110868313138748246363032966239087406314195100073774470965591060671282444566930774102744300301421448155493022724648871073194113 (-4687028008635589161/1250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1043070517876366571639119160748781727242242719480366453574475977396023916084466882125442919444736200223591868760400015576951260899112853761519115621469894190393186108854457715255126263984790584781808491702687459303015275034140487563603661750870274 (-18691386116724220209/5000000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 125 21 4 :=
  .leaf (decodeClippedLeaf 16 563303779845827078447398743093917359422419206550444303178682113343657066344772057745054725303244240911437469205302880900625233436274838001522740728230668599956046383991744422653141598497586420531551171322005462436063680490608256245926647082987650 (-1881441195621602647077/500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 125 21 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 125 21 4 :=
  .split 2 false packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 125 21 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3227794889715644985405238547240339459817417850083703542740587388071285570805375090133247520659871182162098160304934541490159653613099868697723019105959853843130203604670609404829886068834068648029088783949100383248292193113880551436392383914262657 (-116987903325127251939/31250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2327876666457071374143093859996371849522780958552039512575410508315771887534284071027214839857624216491936769218133942294553218775588809152718499564850697609170649408521987818505505448810423047986333729834756463132173688020381671092773931311857922 (-934732075939978380813/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1204265260672108626733423718157134204857104606635123918387058941088782231622634741079524201405576984364031842999546502665280260963833464525637200067003698356283205439153805804286742955214254132947640716985151347685413089191367837822536938216689922 (-1869716776222112196513/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2165818363698408943066716488777784407887100603875633500633337298770395061948378782300043914103120766574257454251466977817376092447893405582841102175519304168421932379213475725245508109485923749222561199430457023141836578373104144510420555466420482 (-375688014975395113119/100000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 125 21 4 :=
  .leaf (decodeClippedLeaf 16 1917821518816878282961835247254985394056116225871321339236050638263561878942749523069925271813469917523271979263974071571877688898813976846203170092927646156470755012296816165926977662499551517670509018488751228929441367077979087337874436934451330 (-470128262368367386647/125000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 125 21 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 125 21 4 :=
  .split 2 true packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 125 21 4 :=
  .split 1 true packedTree6 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree17OK⟩

private theorem tree_checked : tree.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  rw [show tree=packedTree18 from rfl]
  exact packedTree18OK

private theorem numeric310Collision18S0CompactSplitPartTafGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![false,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,true],![false,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains X (![![0,1,2],![0,1,2],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![false,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision18S0CompactSplitPartTafGrouped4Support16

#print axioms solution
