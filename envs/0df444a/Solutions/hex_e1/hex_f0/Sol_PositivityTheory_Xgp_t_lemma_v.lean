-- Prove2me | solution 1 for PositivityTheory.Xgp.t_lemma_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:24:22.790664+00:00
-- url     : https://prove2.me/submissions/1e7c7865-b35f-4eac-89be-8423132980cf

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_a4.hex_e5.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenFibreExists
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_6e.hex_39.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_X_lemma_v
import Theorems.hex_2c.hex_d2.Thm_PositivityTheory_Xgp_lemma_v_divCycle_of_notMem
import Theorems.hex_19.hex_31.Thm_PositivityTheory_Xgp_lemma_v_finsum_eq_sum
import Theorems.hex_35.hex_f0.Thm_PositivityTheory_Xgp_lemma_v_sub_eq_cycR
import Theorems.hex_fb.hex_52.Thm_PositivityTheory_Xgp_lemma_v_geoNum_nonneg
import Theorems.hex_fa.hex_6f.Thm_PositivityTheory_Xgp_lemma_v_not_isHorizontal
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_f1.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_kleimanNef
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp
theorem _root_.solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ) (L : Fin D → HermLine ι) (A B : HermLine ι) (T : Finset ℕ) (α : ℕ → ℝ), IsArithVar P (D + 1) → (∀ j, IsSmoothHerm (L j)) → IsSmoothHerm A → IsSmoothHerm B → (∀ p ∈ T, p.Prime ∧ 0 ≤ α p) → VertClose P T α A B → (∀ p ∈ T, ∀ j, NefAt P p (L j).a) → |II K ι P (D + 1) (Fin.snoc L A) - II K ι P (D + 1) (Fin.snoc L B)| ≤ (∑ p ∈ T, α p * Real.log p) * ptsIntegral P (pot L) fun _ => 1 := by
  intro hIn II hII K _ ι _ P D L A B T α hP hL hA hB hT hV hnef
  classical
  obtain ⟨f, g, df, dg, hf, hg, hfP, hgP, hd, hn, hout, hin⟩ := hV
  rw [PositivityTheory.Xgp.lemma_v.sub_eq_cycR (hII.1 K ι) hP hL hA hB hf hg hfP hgP hd hn]
  set S : Finset (Ideal (MRing ι)) := (divSupp_finite P f).toFinset ∪ (divSupp_finite P g).toFinset ∪
    T.biUnion fun p => (divSupp_finite P (C (p : ℤ) : MRing ι)).toFinset with hS
  have hrhs : (∑ p ∈ T, α p * Real.log p) * ptsIntegral P (pot L) (fun _ => 1) =
      ∑ W ∈ S, ∑ p ∈ T, α p * Real.log p *
        ((divCycle P (C (p : ℤ)) W : ℝ) * (geoNum D W (fun j => (L j).a) : ℝ)) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hIn.degree K ι P D L p hP hL (hT p hp).1, PositivityTheory.Xgp.lemma_v.finsum_eq_sum P _ _ S, Finset.mul_sum]
    exact (Finset.subset_biUnion_of_mem (fun p : ℕ => (divSupp_finite P (C (p : ℤ) : MRing ι)).toFinset) hp).trans
      Finset.subset_union_right
  have hpos : ∀ W, ∀ p ∈ T, 0 ≤ (divCycle P (C (p : ℤ)) W : ℝ) * (geoNum D W (fun j => (L j).a) : ℝ) ∧
      (divCycle P (C (p : ℤ)) W : ℝ) * |(geoNum D W (fun j => (L j).a) : ℝ)| =
        (divCycle P (C (p : ℤ)) W : ℝ) * (geoNum D W (fun j => (L j).a) : ℝ) := by
    intro W p hp
    by_cases hW : W ∈ divSupp P (C (p : ℤ))
    · have h0 : (0 : ℝ) ≤ (geoNum D W (fun j => (L j).a) : ℝ) := by
        exact_mod_cast PositivityTheory.Xgp.lemma_v.geoNum_nonneg hIn.kleimanNef hP (hT p hp).1 (hnef p hp) hW
      exact ⟨mul_nonneg (Nat.cast_nonneg _) h0, by rw [abs_of_nonneg h0]⟩
    · rw [PositivityTheory.Xgp.lemma_v.divCycle_of_notMem hW]
      simp
  have hterm : ∀ W, ∀ p ∈ T, 0 ≤ α p * Real.log p *
      ((divCycle P (C (p : ℤ)) W : ℝ) * (geoNum D W (fun j => (L j).a) : ℝ)) := fun W p hp =>
    mul_nonneg (mul_nonneg (hT p hp).2 (Real.log_natCast_nonneg p)) (hpos W p hp).1
  rw [hrhs]
  unfold cycR
  rw [PositivityTheory.Xgp.lemma_v.finsum_eq_sum P f _ S (Finset.subset_union_left.trans Finset.subset_union_left),
    PositivityTheory.Xgp.lemma_v.finsum_eq_sum P g _ S (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_)
  rw [← sub_mul]
  by_cases hW : charOf W ∈ T
  · refine le_trans ?_ (Finset.single_le_sum (hterm W) hW)
    rw [if_neg (PositivityTheory.Xgp.lemma_v.not_isHorizontal (hT _ hW).1.ne_zero), abs_mul, abs_mul,
      abs_of_nonneg (Real.log_natCast_nonneg _), ← (hpos W _ hW).2]
    refine (mul_le_mul_of_nonneg_right (hin W hW)
      (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _))).trans (le_of_eq ?_)
    ring
  · rw [hout W hW, sub_self, zero_mul, abs_zero]
    exact Finset.sum_nonneg (hterm W)
end PositivityTheory.Xgp
