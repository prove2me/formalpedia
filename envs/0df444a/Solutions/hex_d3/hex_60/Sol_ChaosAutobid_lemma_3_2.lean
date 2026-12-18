-- Prove2me | solution 1 for ChaosAutobid.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:22.032033+00:00
-- url     : https://prove2.me/submissions/8f2e0031-9c20-4995-9198-be4c98a0dae2

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

open MeasureTheory ChaosAutobid

namespace ChaosAutobid.Lemma32

/-- the density of the continuum -/
noncomputable def rho (h : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (1.1:ℝ) 1.9) (fun p => max (deriv h p * (1 / (1 - p))) 0)

lemma rho_nonneg (h : ℝ → ℝ) (p : ℝ) : 0 ≤ rho h p := by
  unfold rho Set.indicator
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma rho_integrable (h : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval h 1.1 1.9) :
    Integrable (rho h) := by
  unfold rho
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  have h1 : IntegrableOn (deriv h) (Set.Icc (1.1:ℝ) 1.9) := by
    have := hac.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at this
    exact this
  have h2 : IntegrableOn (fun p => deriv h p * (1 / (1 - p))) (Set.Icc (1.1:ℝ) 1.9) := by
    apply h1.mul_continuousOn _ isCompact_Icc
    apply ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
    intro x hx hx0; simp at hx0; linarith [hx.1]
  exact h2.pos_part

theorem main (h : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval h 1.1 1.9)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ h x ∧ deriv h x < 0) :
    ∃ (S : System 1) (c : ℝ), ∀ m ∈ Set.Icc (1.1 : ℝ) 1.9,
      S.utility (fun _ => m) 0 = h m + c := by
  let S : System 1 :=
    { k := 0
      inst :=
        { val := fun _ => Fin.elim0
          val_nonneg := fun _ j => Fin.elim0 j
          reserve := Fin.elim0
          reserve_nonneg := fun j => Fin.elim0 j }
      ncont := 1
      cont := fun _ =>
        { owner := 0
          density := rho h
          density_nonneg := rho_nonneg h
          integrableOn := fun _ => (rho_integrable h hac).integrableOn } }
  refine ⟨S, -h 1.1, fun m hm => ?_⟩
  have hu : S.utility (fun _ => m) 0 = ∫ p in Set.Ico 0 m, (1 - p) * rho h p := by
    simp [S, System.utility, Instance.utility, Continuum.utility]
  rw [hu]
  have h1 : (fun p => (1 - p) * rho h p) =
      Set.indicator (Set.Icc (1.1:ℝ) 1.9) (fun p => (1 - p) * max (deriv h p * (1 / (1 - p))) 0) := by
    funext p; unfold rho Set.indicator; split_ifs <;> simp
  rw [h1, setIntegral_indicator measurableSet_Icc]
  have h2 : Set.Ico 0 m ∩ Set.Icc (1.1:ℝ) 1.9 = Set.Ico 1.1 m := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; refine ⟨⟨by linarith, h2⟩, h1, by linarith [hm.2]⟩
  rw [h2]
  have hae : ∀ᵐ x, x ∈ Set.Ico (1.1:ℝ) m →
      (1 - x) * max (deriv h x * (1 / (1 - x))) 0 = deriv h x := by
    have := (ae_restrict_iff' measurableSet_Icc).1 hderiv
    filter_upwards [this] with x hx hxm
    have hxI : x ∈ Set.Icc (1.1:ℝ) 1.9 := ⟨hxm.1, by linarith [hxm.2, hm.2]⟩
    have hd := (hx hxI).2
    have hne : 1 - x < 0 := by linarith [hxI.1]
    have hpos : 0 < deriv h x * (1 / (1 - x)) := by
      apply mul_pos_of_neg_of_neg hd; rw [one_div]; exact inv_lt_zero.2 hne
    rw [max_eq_left hpos.le]
    field_simp [hne.ne]
  rw [setIntegral_congr_ae measurableSet_Ico hae, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.1,
    (hac.mono ?_).integral_deriv_eq_sub]
  · ring
  · rw [Set.uIcc_of_le hm.1, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl hm.2

end ChaosAutobid.Lemma32

theorem solution (h : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval h 1.1 1.9)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ h x ∧ deriv h x < 0) :
    ∃ (S : System 1) (c : ℝ), ∀ m ∈ Set.Icc (1.1 : ℝ) 1.9,
      S.utility (fun _ => m) 0 = h m + c :=
  ChaosAutobid.Lemma32.main h hac hderiv
