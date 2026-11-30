-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.first_packet_bound_of_unit_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:50.298396+00:00
-- url     : https://prove2.me/submissions/e9ddacd5-9c98-4d56-8a03-4cb4e2ed9ae6

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_40.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_pairs_eq_loop_union_unit
import Theorems.hex_58.hex_05.Thm_Formalism_MainNotions_BridgeLemma_disjoint_nongeneric_loop_unit
import Theorems.hex_4f.hex_40.Thm_Formalism_MainNotions_BridgeLemma_gamma_factor_pos
import Theorems.hex_98.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_cubic_factor_bounds
import Theorems.hex_ac.hex_56.Thm_P2M_Formalism_MainNotions_BridgeLemma_Dstar_pos__836dca04e73c
import Theorems.hex_74.hex_97.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_loop_sum_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (large₂ : SizeData₂ D) {cL c C : ℝ}
    (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1))
    (h2a : UnitaryVolumeMass.c2aG D) (hB3 : ∀ u u', UnitaryVolumeMass.LoopPairSumBound D u u' cL) (hN : ∀ u u', NGOneAt D large₂ u u' C)
    (hk : 3 ≤ (cL - c) * (D.R.k : ℝ) * Real.log (D.R.k : ℝ)) (hL : 3 ≤ (D.R.m : ℝ) ^ 5 * large₂.sc.L) :
    UnitaryVolumeMass.NonGenericKernelBound D large₂ c (C + 1) := by
  intro u u'
  obtain ⟨hA, hAb⟩ := nongeneric_loop_sum_bound D h0 h1 (hB3 u u')
  obtain ⟨hB, hBb⟩ := hN u u'
  have hg := gamma_factor_pos D h0 h1
  obtain ⟨hf0, hf1⟩ := cubic_factor_bounds D h0 h1
  have hdis := disjoint_nongeneric_loop_unit D u u'
  have hUn := HasSum.add_disjoint (f := fun q : D.s.Pair u u' => ‖D.s.pval q‖) hdis hA.hasSum hB.hasSum
  have hUc := HasSum.add_disjoint (f := fun q : D.s.Pair u u' => D.s.pval q) hdis
    (Summable.of_norm hA).hasSum (Summable.of_norm hB).hasSum
  have hsumP : Summable (fun p : (pairsIn D.s (famNG D.s) : Set (D.s.Pair u u')) => ‖D.s.pval p.1‖) := by
    rw [nongeneric_pairs_eq_loop_union_unit D u u']; exact hUn.summable
  have hts : (∑' p : (pairsIn D.s (famNG D.s) : Set (D.s.Pair u u')), D.s.pval p.1) =
      (∑' p : ngLoop D u u', D.s.pval p.1) + ∑' p : ngOne D u u', D.s.pval p.1 := by
    rw [nongeneric_pairs_eq_loop_union_unit D u u']; exact hUc.tsum_eq
  have hle := h2a u u' (famNG D.s) (Or.inr (Or.inl rfl)) (fun t ht => ht.2.1) hsumP
  rw [hts, Complex.add_re] at hle
  have hre : (∑' p : ngLoop D u u', D.s.pval p.1).re ≤ ∑' p : ngLoop D u u', ‖D.s.pval p.1‖ :=
    (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hA)
  set Q : ℝ := ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (by positivity) (Dstar_pos' D u).le
  set X : ℝ := (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ) with hX
  set Y : ℝ := (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L with hY
  set P2 : ℝ := (2 : ℝ) ^ (-((D.R.k : ℝ) - 2 * (D.R.rS : ℝ) - 5)) with hP2
  have hP20 : 0 ≤ P2 := by positivity
  have hf : (0 : ℝ) ≤ (D.R.f : ℝ) := Nat.cast_nonneg _
  have e1 : Real.exp (3 * (D.R.f : ℝ)) * Real.exp (-(cL * X)) ≤ Real.exp (-(c * X)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 3 * (D.R.f : ℝ) ≤ ((cL - c) * (D.R.k : ℝ) * Real.log (D.R.k : ℝ)) * (D.R.f : ℝ) :=
      mul_le_mul_of_nonneg_right hk hf
    rw [hX]; nlinarith
  have e2 : Real.exp (3 * (D.R.f : ℝ)) * Real.exp (C * Y) ≤ Real.exp ((C + 1) * Y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 3 * (D.R.f : ℝ) ≤ ((D.R.m : ℝ) ^ 5 * large₂.sc.L) * (D.R.f : ℝ) := mul_le_mul_of_nonneg_right hL hf
    rw [hY]; nlinarith
  have a1 : gaG D * (∑' p : ngLoop D u u', D.s.pval p.1).re ≤ Real.exp (-(cL * X)) * Q := by
    have := (mul_le_mul_of_nonneg_left hre hg.le).trans hAb
    rw [mul_div_assoc] at this
    have hx : cL * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ) = cL * X := by rw [hX]; ring
    rwa [hx] at this
  have a2 : gaG D * (∑' p : ngOne D u u', D.s.pval p.1).re ≤ P2 * Real.exp (C * Y) * Q := by
    have := hBb
    rw [mul_div_assoc] at this
    have hy : C * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L = C * Y := by rw [hY]; ring
    rwa [hy] at this
  have hx' : c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ) = c * X := by rw [hX]; ring
  have hy' : (C + 1) * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L = (C + 1) * Y := by rw [hY]; ring
  unfold UnitaryVolumeMass.Kng
  rw [hx', hy', mul_div_assoc]
  calc hsNormSq (KOf D.s u u' (famNG D.s))
      ≤ UnitaryVolumeMass.f3 D * gaG D * ((∑' p : ngLoop D u u', D.s.pval p.1).re + (∑' p : ngOne D u u', D.s.pval p.1).re) := hle
    _ = UnitaryVolumeMass.f3 D * (gaG D * (∑' p : ngLoop D u u', D.s.pval p.1).re +
          gaG D * (∑' p : ngOne D u u', D.s.pval p.1).re) := by ring
    _ ≤ UnitaryVolumeMass.f3 D * (Real.exp (-(cL * X)) * Q + P2 * Real.exp (C * Y) * Q) :=
        mul_le_mul_of_nonneg_left (add_le_add a1 a2) hf0
    _ ≤ Real.exp (3 * (D.R.f : ℝ)) * (Real.exp (-(cL * X)) * Q + P2 * Real.exp (C * Y) * Q) :=
        mul_le_mul_of_nonneg_right hf1 (by positivity)
    _ = (Real.exp (3 * (D.R.f : ℝ)) * Real.exp (-(cL * X))) * Q +
          P2 * (Real.exp (3 * (D.R.f : ℝ)) * Real.exp (C * Y)) * Q := by ring
    _ ≤ Real.exp (-(c * X)) * Q + P2 * Real.exp ((C + 1) * Y) * Q :=
        add_le_add (mul_le_mul_of_nonneg_right e1 hQ0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hP20) hQ0)
    _ = (Real.exp (-(c * X)) + P2 * Real.exp ((C + 1) * Y)) * Q := by ring
end Formalism.MainNotions.BridgeLemma
