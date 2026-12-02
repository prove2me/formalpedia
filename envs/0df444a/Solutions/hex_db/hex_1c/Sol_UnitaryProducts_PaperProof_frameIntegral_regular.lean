-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameIntegral_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:52.397818+00:00
-- url     : https://prove2.me/submissions/72d889a8-5306-4869-b2dd-fde3af2e2a2c

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_c5.hex_d1.Thm_UnitaryProducts_PaperProof_frameIntegrand_regulated
public import Theorems.hex_34.hex_f9.Thm_UnitaryProducts_PaperProof_regulated_continuousAt_off_countable
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {K G V : ℝ → 𝕄} {a b : ℝ} (hab : a ≤ b)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) :
    ContinuousOn (frameIntegral K G V a) (Icc a b) ∧ frameIntegral K G V a a = 0 ∧
      ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E →
        HasDerivAt (frameIntegral K G V a) (frameIntegrand K G V t) t := by
  have hr := frameIntegrand_regulated hKr hGr hVc
  have hi := hr.intervalIntegrable_on hab
  obtain ⟨E, hE, hc⟩ := regulated_continuousAt_off_countable hab hr
  refine ⟨(intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).mono
    Icc_subset_uIcc, by simp [frameIntegral], E, hE, fun t ht hn ↦ ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (Ioo_subset_Icc_self ht))))
    ⟨Ioc a b, Ioc_mem_nhds ht.1 ht.2, hi.1.aestronglyMeasurable⟩ (hc t ht hn)
end UnitaryProducts.PaperProof
