-- Prove2me | solution 1 for ProcessingNetworks.CTMCFoster.uniformized_drift_iff
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T05:14:19.685846+00:00
-- url     : https://prove2.me/submissions/bb2a432b-9983-44d3-9d1a-e071d6373674

import Mathlib
import Definitions.hex_2f.hex_83.Def_MatrixAnalytic_ProductForm_Chain
import Definitions.hex_e7.hex_34.Def_ProcessingNetworks_CTMCFoster_uniformizedPMF
import Definitions.hex_4e.hex_e3.Def_ProcessingNetworks_CTMCFoster_DriftConditionAt

open MatrixAnalytic.ProductForm ProcessingNetworks.CTMCFoster

theorem solution {S : Type*} [Countable S] [DecidableEq S] {Λ : S → S → ℝ}
    (hΛ : IsGeneratorC Λ) {η : ℝ} (hle : ∀ i, holdRate Λ i ≤ η)
    (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (C : Set S) (V : S → ℝ) (hV : ∀ i, 0 ≤ V i) (i : S) :
    DriftConditionAt Λ V b c C i ↔
      Summable (fun j => (uniformizedPMF hΛ hle i j).toReal * V j) ∧
        ∑' j, (uniformizedPMF hΛ hle i j).toReal * V j ≤
          V i - c / η + C.indicator (fun _ => b / η) i := by
  have hrate : 0 < holdRate Λ i := neg_pos.mpr (hΛ.2.1 i)
  have hη : 0 < η := hrate.trans_le (hle i)
  -- the real entries of the row
  have hentry : ∀ j, (uniformizedPMF hΛ hle i j).toReal
      = Λ i j / η + (if j = i then 1 else 0) := by
    intro j
    have hnn : 0 ≤ (if j = i then 1 - holdRate Λ i / η else Λ i j / η) := by
      split_ifs with h
      · exact sub_nonneg.mpr ((div_le_one hη).mpr (hle i))
      · exact div_nonneg (hΛ.1 i j (Ne.symm h)) hη.le
    change (ENNReal.ofReal (if j = i then 1 - holdRate Λ i / η else Λ i j / η)).toReal = _
    rw [ENNReal.toReal_ofReal hnn]
    by_cases hj : j = i
    · subst hj; simp only [if_true]; unfold holdRate; rw [neg_div]; ring
    · simp [hj]
  have hfun : (fun j => (uniformizedPMF hΛ hle i j).toReal * V j)
      = fun j => (Λ i j * V j) / η + (if j = i then V i else 0) := by
    funext j
    rw [hentry j]
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]; ring
  have hg : HasSum (fun j : S => if j = i then V i else 0) (V i) := hasSum_ite_eq i (V i)
  have hsumm : Summable (fun j => (uniformizedPMF hΛ hle i j).toReal * V j)
      ↔ Summable (fun j => Λ i j * V j) := by
    rw [hfun]
    constructor
    · intro h
      have h2 := (h.sub hg.summable).mul_left η
      refine h2.congr (fun j => ?_)
      simp only [Pi.sub_apply, add_sub_cancel_right]
      field_simp
    · intro h
      exact (h.div_const η).add hg.summable
  have hind : C.indicator (fun _ => b / η) i = C.indicator (fun _ => b) i / η := by
    by_cases hi : i ∈ C <;> simp [hi]
  constructor
  · rintro ⟨hs, hle'⟩
    refine ⟨hsumm.mpr hs, ?_⟩
    rw [hfun, ((hs.div_const η).hasSum.add hg).tsum_eq, tsum_div_const, hind]
    have : (∑' j, Λ i j * V j) / η ≤ (-c + C.indicator (fun _ => b) i) / η :=
      div_le_div_of_nonneg_right hle' hη.le
    have e : (-c + C.indicator (fun _ => b) i) / η = -(c / η) + C.indicator (fun _ => b) i / η := by
      ring
    linarith
  · rintro ⟨hs, hle'⟩
    have hs' := hsumm.mp hs
    refine ⟨hs', ?_⟩
    rw [hfun, ((hs'.div_const η).hasSum.add hg).tsum_eq, tsum_div_const, hind] at hle'
    have h1 : (∑' j, Λ i j * V j) / η ≤ (-c + C.indicator (fun _ => b) i) / η := by
      have e : (-c + C.indicator (fun _ => b) i) / η = -(c / η) + C.indicator (fun _ => b) i / η := by
        ring
      linarith
    exact (div_le_div_iff_of_pos_right hη).mp h1
