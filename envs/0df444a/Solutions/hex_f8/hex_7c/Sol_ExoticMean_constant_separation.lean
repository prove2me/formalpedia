-- Prove2me | solution 1 for ExoticMean.constant_separation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:25.114885+00:00
-- url     : https://prove2.me/submissions/87803e0f-31cb-4a49-9daa-6ad4f46b0e96

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Theorems.hex_2d.hex_14.Thm_ExoticMean_linfty_ae_norm_le
public import Theorems.hex_c4.hex_46.Thm_ExoticMean_one_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47
namespace ExoticMean
theorem _root_.solution (c : ℝ) (v : LinftyPer)
    (hv : v ∈ vanishingOnDenseOpen) : |c| ≤ ‖c • one + v‖ := by
  obtain ⟨O, hOo, hOd, hv⟩ := hv
  have hgood : ∀ᵐ r ∂volume, r ∈ O → |c| ≤ ‖c • one + v‖ := by
    filter_upwards [hv, one_ae, Lp.coeFn_smul c one.val,
      Lp.coeFn_add (c • one.val) v.val,
      linfty_ae_norm_le ((c • one + v).val)] with r hvr h1 hc hsum hbound
    intro hrO
    have heq : (c • one + v).val r = c := by
      change (c • one.val + v.val) r = c
      simp only [Pi.add_apply] at hsum
      simp only [Pi.smul_apply] at hc
      rw [hsum, hc, h1, hvr hrO]
      simp
    change |c| ≤ ‖(c • one + v).val‖
    simpa only [heq, Real.norm_eq_abs] using hbound
  obtain ⟨r, hr⟩ := (Measure.dense_of_ae hgood).inter_open_nonempty O hOo hOd.nonempty
  exact hr.2 hr.1
end ExoticMean
