-- Prove2me | solution 1 for DualMirrorAlloc.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:52:40.996514+00:00
-- url     : https://prove2.me/submissions/6f58693c-caf6-438c-8e16-76486281c9e6

import Mathlib
import Definitions.hex_fb.hex_79.Def_DualMirrorAlloc_Model
import Theorems.hex_38.hex_0a.Thm_DualMirrorAlloc_proposition_1

open MeasureTheory DualMirrorAlloc

private lemma fstar_bddAbove {S : Type*} {d m : ℕ}
    (R : Requests S d m) (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (s : S) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    BddAbove ((fun x => R.f s x - mu ⬝ᵥ R.b s x) '' R.X s) := by
  refine ⟨fbar, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hf_le : R.f s x ≤ fbar := ((hA1.2.2 s).2 x hx).1.2
  have hb_nonneg : 0 ≤ R.b s x := ((hA1.2.2 s).2 x hx).2.1
  have hdot : 0 ≤ mu ⬝ᵥ R.b s x :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hmu j) (hb_nonneg j)
  linarith

private lemma fstar_bounds {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (s : S) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    0 ≤ fstar R s mu ∧ fstar R s mu ≤ fbar := by
  have hbdd := fstar_bddAbove R fbar bbar hA1 s mu hmu
  have h0mem : (0 : Fin d → ℝ) ∈ R.X s := hmodel.zero_mem s
  have hne : ((fun x => R.f s x - mu ⬝ᵥ R.b s x) '' R.X s).Nonempty :=
    ⟨R.f s 0 - mu ⬝ᵥ R.b s 0, ⟨0, h0mem, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · have h0val : 0 ≤ R.f s 0 - mu ⬝ᵥ R.b s 0 := by
      rw [hmodel.b_zero s, dotProduct_zero, sub_zero]
      exact hmodel.f_nonneg s 0 h0mem
    exact le_trans h0val (le_csSup hbdd ⟨0, h0mem, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hf_le : R.f s x ≤ fbar := ((hA1.2.2 s).2 x hx).1.2
    have hb_nonneg : 0 ≤ R.b s x := ((hA1.2.2 s).2 x hx).2.1
    have hdot : 0 ≤ mu ⬝ᵥ R.b s x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hmu j) (hb_nonneg j)
    linarith

private lemma OPT_bounds {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (T : ℕ) (γ : Fin T → S) :
    0 ≤ OPT R ρ γ ∧ OPT R ρ γ ≤ (T : ℝ) * fbar := by
  let V : Set ℝ := {v | ∃ x : Fin T → Fin d → ℝ, (∀ t, x t ∈ R.X (γ t)) ∧
    (∑ t, R.b (γ t) (x t)) ≤ (T : ℝ) • ρ ∧ v = ∑ t, R.f (γ t) (x t)}
  have h0in : (∑ t : Fin T, R.f (γ t) 0) ∈ V := by
    refine ⟨fun _ => 0, fun t => hmodel.zero_mem (γ t), ?_, rfl⟩
    intro j
    have hsum0 : (∑ t : Fin T, R.b (γ t) 0) j = 0 := by
      simp [hmodel.b_zero]
    rw [hsum0, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg T) (le_of_lt (hmodel.rho_pos j))
  have hne : V.Nonempty := ⟨_, h0in⟩
  have hle : ∀ v ∈ V, v ≤ (T : ℝ) * fbar := by
    rintro v ⟨x, hx, _, rfl⟩
    calc
      ∑ t : Fin T, R.f (γ t) (x t)
          ≤ ∑ _t : Fin T, fbar := Finset.sum_le_sum fun t _ => ((hA1.2.2 (γ t)).2 (x t) (hx t)).1.2
      _ = (T : ℝ) * fbar := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbdd : BddAbove V := ⟨(T : ℝ) * fbar, hle⟩
  refine ⟨?_, csSup_le hne hle⟩
  have h0nonneg : 0 ≤ ∑ t : Fin T, R.f (γ t) 0 :=
    Finset.sum_nonneg fun t _ => hmodel.f_nonneg (γ t) 0 (hmodel.zero_mem (γ t))
  exact le_trans h0nonneg (le_csSup hbdd h0in)

theorem solution {S : Type*} [MeasurableSpace S] {d m : ℕ} (hm : 0 < m)
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (T : ℕ) (hT : 1 ≤ T)
    (hOPT : Measurable (fun γ : Fin T → S => OPT R ρ γ))
    (hfstar : ∀ mu ∈ orthant m, Measurable (fun s => fstar R s mu))
    (P : Measure S) [IsProbabilityMeasure P]
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    ∫ γ, OPT R ρ γ ∂(Measure.pi fun _ : Fin T => P) =
        τ / T * ∫ γ, OPT R ρ γ ∂(Measure.pi fun _ : Fin T => P) +
          (T - τ) / T * ∫ γ, OPT R ρ γ ∂(Measure.pi fun _ : Fin T => P) ∧
      τ / T * ∫ γ, OPT R ρ γ ∂(Measure.pi fun _ : Fin T => P) +
          (T - τ) / T * ∫ γ, OPT R ρ γ ∂(Measure.pi fun _ : Fin T => P) ≤
        τ * dualBar R ρ P mu + (T - τ) * fbar := by
  let μP : Measure (Fin T → S) := Measure.pi (fun _ : Fin T => P)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  refine ⟨?_, ?_⟩
  · field_simp [hTne]
    ring
  · have hOPT_int : Integrable (fun γ : Fin T → S => OPT R ρ γ) μP := by
      refine Integrable.of_bound hOPT.aestronglyMeasurable ((T : ℝ) * fbar) ?_
      filter_upwards with γ
      have hb := OPT_bounds R ρ hmodel fbar bbar hA1 T γ
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have hOPT_le_Tfbar : ∫ γ, OPT R ρ γ ∂μP ≤ (T : ℝ) * fbar := by
      calc
        ∫ γ, OPT R ρ γ ∂μP
            ≤ ∫ _γ, ((T : ℝ) * fbar) ∂μP := by
              refine integral_mono hOPT_int (integrable_const _) fun γ => ?_
              exact (OPT_bounds R ρ hmodel fbar bbar hA1 T γ).2
        _ = (T : ℝ) * fbar := by
              rw [integral_const, probReal_univ, one_smul]
    have hfstar_meas : Measurable (fun s => fstar R s mu) := hfstar mu hmu
    have hfstar_coord_int : ∀ t : Fin T, Integrable (fun γ : Fin T → S => fstar R (γ t) mu) μP := by
      intro t
      refine Integrable.of_bound (hfstar_meas.comp (measurable_pi_apply t)).aestronglyMeasurable
        fbar ?_
      filter_upwards with γ
      have hb := fstar_bounds R ρ hmodel fbar bbar hA1 (γ t) mu hmu
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have hdualFn_int : Integrable (fun γ : Fin T → S => dualFn R ρ mu γ) μP := by
      unfold dualFn
      exact (integrable_finsetSum Finset.univ fun t _ => hfstar_coord_int t).add
        (integrable_const _)
    have hcoord_eq : ∀ t : Fin T,
        ∫ γ, fstar R (γ t) mu ∂μP = ∫ s, fstar R s mu ∂P := by
      intro t
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin T => P) t
      have hmap : Measure.map (Function.eval t) μP = P := hmp.map_eq
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
        hfstar_meas.aestronglyMeasurable]
    have hdualFn_integral : ∫ γ, dualFn R ρ mu γ ∂μP = (T : ℝ) * dualBar R ρ P mu := by
      unfold dualFn dualBar
      rw [integral_add (integrable_finsetSum Finset.univ fun t _ => hfstar_coord_int t)
          (integrable_const _)]
      rw [integral_finsetSum Finset.univ fun t _ => hfstar_coord_int t]
      simp_rw [hcoord_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [integral_const, probReal_univ, one_smul]
      ring
    have hOPT_le_Tdual : ∫ γ, OPT R ρ γ ∂μP ≤ (T : ℝ) * dualBar R ρ P mu := by
      rw [← hdualFn_integral]
      refine integral_mono hOPT_int hdualFn_int fun γ => ?_
      exact DualMirrorAlloc.proposition_1 R ρ hmodel T γ mu hmu fun t =>
        fstar_bddAbove R fbar bbar hA1 (γ t) mu hmu
    have h1 : τ / (T : ℝ) * ∫ γ, OPT R ρ γ ∂μP ≤ τ * dualBar R ρ P mu := by
      have hcoeff : 0 ≤ τ / (T : ℝ) := div_nonneg hτ0 (le_of_lt hTpos)
      calc
        τ / (T : ℝ) * ∫ γ, OPT R ρ γ ∂μP
            ≤ τ / (T : ℝ) * ((T : ℝ) * dualBar R ρ P mu) :=
              mul_le_mul_of_nonneg_left hOPT_le_Tdual hcoeff
        _ = τ * dualBar R ρ P mu := by field_simp [hTne]
    have h2 : ((T : ℝ) - τ) / (T : ℝ) * ∫ γ, OPT R ρ γ ∂μP ≤ ((T : ℝ) - τ) * fbar := by
      have hcoeff : 0 ≤ ((T : ℝ) - τ) / (T : ℝ) := div_nonneg (by linarith) (le_of_lt hTpos)
      calc
        ((T : ℝ) - τ) / (T : ℝ) * ∫ γ, OPT R ρ γ ∂μP
            ≤ ((T : ℝ) - τ) / (T : ℝ) * ((T : ℝ) * fbar) :=
              mul_le_mul_of_nonneg_left hOPT_le_Tfbar hcoeff
        _ = ((T : ℝ) - τ) * fbar := by field_simp [hTne]
    linarith
