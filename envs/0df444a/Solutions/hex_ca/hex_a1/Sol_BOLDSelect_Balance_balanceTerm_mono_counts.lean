-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_mono_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:36:35.455167+00:00
-- url     : https://prove2.me/submissions/b6a6767d-ee2d-4ead-94be-9339e8d93f36

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_76.hex_b5.Thm_BOLDSelect_Balance_rateD_nonneg_of_ge
import Theorems.hex_0d.hex_49.Thm_BOLDSelect_Balance_rateD_nonpos_of_le
import Theorems.hex_fb.hex_46.Thm_BOLDSelect_Balance_rateI_toReal_le_of_le_of_le_mean
import Theorems.hex_7a.hex_31.Thm_BOLDSelect_Balance_rateI_toReal_le_of_mean_le_of_le

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


private lemma rateE_eq_ofReal'' {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (v s : ℝ)
    (h : (v, s) ∈ effDom Fam x) :
    rateE Fam x v s = ENNReal.ofReal (rateI Fam x v s).toReal := by
  have htop : rateI Fam x v s ≠ ⊤ := interior_subset h
  have hnn := rateI_nonneg Fam x v s (hFam _ _)
  have hbot : rateI Fam x v s ≠ ⊥ := by
    intro hb; rw [hb] at hnn; exact absurd hnn (by simp)
  obtain ⟨r, hr, hEq⟩ : ∃ r : ℝ, 0 ≤ r ∧ rateI Fam x v s = r :=
    ⟨_, EReal.toReal_nonneg hnn, (EReal.coe_toReal htop hbot).symm⟩
  unfold rateE
  rw [hEq, EReal.toReal_coe,
    show ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr], EReal.toENNReal_coe]

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (N N' : Fin M → ℕ) (θ : Fin M → ℝ)
    (b x : Fin M) (hlt : θ x < θ b)
    (hib : Integrable id (Fam b (θ b))) (hmb : ∫ t, t ∂(Fam b (θ b)) = θ b)
    (hix : Integrable id (Fam x (θ x))) (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hdb : ∀ u ∈ Icc (θ x) (θ b), (u, θ b) ∈ effDom Fam b)
    (hdx : ∀ u ∈ Icc (θ x) (θ b), (u, θ x) ∈ effDom Fam x)
    (hsb : StrictMonoOn (fun u => rateD Fam b u (θ b)) (Icc (θ x) (θ b)))
    (hsx : StrictMonoOn (fun u => rateD Fam x u (θ x)) (Icc (θ x) (θ b)))
    (hNb : N b ≤ N' b) (hNx : N' x ≤ N x) (hpos : 0 < N' b) :
    rateE Fam b (root Fam N' θ b x) (θ b) / rateE Fam x (root Fam N' θ b x) (θ x) ≤
      rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x) := by
  have hseg : uIcc (θ b) (θ x) = Icc (θ x) (θ b) := uIcc_of_ge hlt.le
  have hdb' : ∀ u ∈ uIcc (θ b) (θ x), (u, θ b) ∈ effDom Fam b := fun u hu => hdb u (hseg ▸ hu)
  have hdx' : ∀ u ∈ uIcc (θ b) (θ x), (u, θ x) ∈ effDom Fam x := fun u hu => hdx u (hseg ▸ hu)
  obtain ⟨hu, he⟩ := root_spec Fam N θ b x (hFam _ _) hib hmb (hFam _ _) hix hmx hdb' hdx'
  obtain ⟨hu', he'⟩ := root_spec Fam N' θ b x (hFam _ _) hib hmb (hFam _ _) hix hmx hdb' hdx'
  rw [hseg] at hu hu'
  set u := root Fam N θ b x
  set u' := root Fam N' θ b x
  -- signs of the derivatives at `u`
  have hDb : rateD Fam b u (θ b) ≤ 0 :=
    rateD_nonpos_of_le Fam b (θ b) (hFam _ _) hib hmb u hu.2
      (fun v hv => hdb v ⟨hu.1.trans hv.1, hv.2⟩)
  have hDx : 0 ≤ rateD Fam x u (θ x) :=
    rateD_nonneg_of_ge Fam x (θ x) (hFam _ _) hix hmx u hu.1
      (fun v hv => hdx v ⟨hv.1, hv.2.trans hu.2⟩)
  -- the new root lies between `u` and `θ b`
  have hle : u ≤ u' := by
    by_contra hcon
    push Not at hcon
    have h1 : rateD Fam b u' (θ b) < rateD Fam b u (θ b) := hsb hu' hu hcon
    have h2 : rateD Fam x u' (θ x) ≤ rateD Fam x u (θ x) := (hsx.monotoneOn) hu' hu hcon.le
    have hNb' : (0 : ℝ) < N' b := by exact_mod_cast hpos
    have e1 : (N' b : ℝ) * rateD Fam b u' (θ b) < N' b * rateD Fam b u (θ b) :=
      mul_lt_mul_of_pos_left h1 hNb'
    have e2 : (N' x : ℝ) * rateD Fam x u' (θ x) ≤ N' x * rateD Fam x u (θ x) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have e3 : (N b : ℝ) * rateD Fam b u (θ b) ≥ N' b * rateD Fam b u (θ b) :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hNb) hDb
    have e4 : (N' x : ℝ) * rateD Fam x u (θ x) ≤ N x * rateD Fam x u (θ x) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hNx) hDx
    linarith
  -- compare the two rates
  have hIb : (rateI Fam b u' (θ b)).toReal ≤ (rateI Fam b u (θ b)).toReal :=
    rateI_toReal_le_of_le_of_le_mean Fam b (θ b) u u' (hFam _ _) hib hmb hle hu'.2
      (fun v hv => hdb v ⟨hu.1.trans hv.1, hv.2⟩)
  have hIx : (rateI Fam x u (θ x)).toReal ≤ (rateI Fam x u' (θ x)).toReal :=
    rateI_toReal_le_of_mean_le_of_le Fam x (θ x) u' u (hFam _ _) hix hmx hu.1 hle
      (fun v hv => hdx v ⟨hv.1, hv.2.trans hu'.2⟩)
  rw [rateE_eq_ofReal'' Fam hFam b _ _ (hdb _ hu'), rateE_eq_ofReal'' Fam hFam x _ _ (hdx _ hu'),
    rateE_eq_ofReal'' Fam hFam b _ _ (hdb _ hu), rateE_eq_ofReal'' Fam hFam x _ _ (hdx _ hu)]
  exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hIb) (ENNReal.ofReal_le_ofReal hIx)

