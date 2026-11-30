-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_atomic_integral_reindex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:06:33.624667+00:00
-- url     : https://prove2.me/submissions/5579c03c-d9dd-4a52-b67c-faa0f65db8c1

import Mathlib
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_b5.hex_d9.Thm_AvramDividend_Classical_avram_locmoll_band_zero_drop_measurable
import Theorems.hex_92.hex_98.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_stopped_true_atom_discounted_cash_summable
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0)
    (F : ℝ → ℝ) :
    let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
    let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
    let μ := (dividendMeasure D ω).restrict S
    Integrable F μ →
    (∫ t in Uᶜ, F t ∂μ) = ∑' s : ℝ≥0, (S ∩ Uᶜ).indicator (fun t : ℝ => μ.real {t} • F t) (s : ℝ) := by 
  classical
  dsimp only
  intro hf
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
  let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
  let μ := (dividendMeasure D ω).restrict S
  let A := S ∩ Uᶜ
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  have hU : MeasurableSet U := avram_locmoll_band_zero_drop_measurable D hD ω
  have hSA : S ⊆ Icc (0 : ℝ) (H : ℝ) := fun t ht => ⟨ht.1.1, ht.2⟩
  obtain ⟨B, hB, hsupport, _⟩ :=
    avram_p4_d_dividend_original_stopped_true_atom_discounted_cash_summable X x 0 le_rfl D hD ω H
  have hcount : A.Countable := hB.mono (fun t ht => by
    have hd := dividendStrategy_le_rightLimit D hD ω t.toNNReal
    have hp : 0 < rightLimit D t.toNNReal ω - D t.toNNReal ω :=
      sub_pos.mpr (lt_of_le_of_ne hd (Ne.symm (show rightLimit D t.toNNReal ω ≠ D t.toNNReal ω from ht.2)))
    apply hsupport
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem (hSA ht.1)]
    have h := dividendMeasure_singleton_eq_rightLimit_sub D hD ω t.toNNReal
    rw [Real.coe_toNNReal _ ht.1.1.1] at h
    rw [h]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp))
  have hrestrict : μ.restrict Uᶜ = μ.restrict A := by
    dsimp only [μ,A]
    rw [Measure.restrict_restrict hU.compl, Measure.restrict_restrict (hS.inter hU.compl)]
    congr 1
    ext t
    simp only [mem_inter_iff]
    tauto
  have hInt : IntegrableOn F A μ := hf.integrableOn
  change (∫ t in Uᶜ, F t ∂μ) = _
  rw [show (∫ t in Uᶜ, F t ∂μ) = ∫ t in A, F t ∂μ from by rw [show μ.restrict Uᶜ = μ.restrict A from hrestrict]]
  rw [setIntegral_countable F hcount hInt, tsum_subtype A (fun t : ℝ => μ.real {t} • F t)]
  let f : ℝ → ℝ := fun t => A.indicator (fun t => μ.real {t} • F t) t
  change (∑' t : ℝ, f t) = _
  have hsupp : Function.support f ⊆ Ici (0 : ℝ) := by
    intro t ht
    by_contra hn
    apply ht
    exact indicator_of_notMem (fun ha => hn ha.1.1.1) _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  change (∑' s : ℝ≥0, f (s : ℝ)) = _
  rfl
