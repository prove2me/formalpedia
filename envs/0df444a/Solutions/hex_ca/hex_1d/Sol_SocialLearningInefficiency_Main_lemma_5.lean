-- Prove2me | solution 1 for SocialLearningInefficiency.Main.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:57:39.928861+00:00
-- url     : https://prove2.me/submissions/62b99e59-8374-408b-8a40-bfde236a2a77

import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section
open SocialLearningInefficiency.Main MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {m : Model Ω} {α : ℝ}

private lemma hmono (m : Model Ω) : Monotone (highCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma lmono (m : Model Ω) : Monotone (lowCDF m) := by
  intro x y h
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => le_trans hω h)

private lemma fmono (m : Model Ω) : Monotone (unconditionalCDF m) := by
  intro x y h
  exact div_le_div_of_nonneg_right (add_le_add (hmono m h) (lmono m h)) (by norm_num)

private lemma fnonneg (m : Model Ω) (x : ℝ) : 0 ≤ unconditionalCDF m x := by
  unfold unconditionalCDF highCDF lowCDF
  positivity

private lemma fcont (hc : ContinuousPrivateCDFs m) : Continuous (unconditionalCDF m) :=
  (hc.1.add hc.2).div_const _

private lemma low_bounds (hb : BayesConsistentPrivateBeliefs m) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ 1 / 2) : unconditionalCDF m q ≤ lowCDF m q ∧
    lowCDF m q ≤ 2 * unconditionalCDF m q ∧ highCDF m q ≤ 2 * q * unconditionalCDF m q := by
  obtain ⟨e, f⟩ := hb.2 q ⟨hq.le, by linarith⟩
  have hI := intervalIntegral.integral_nonneg_of_forall (μ := volume) hq.le (fnonneg m)
  have H : 0 ≤ highCDF m q := ENNReal.toReal_nonneg
  have E : 2 * unconditionalCDF m q = highCDF m q + lowCDF m q := by
    unfold unconditionalCDF; ring
  have h := mul_le_mul_of_nonneg_right hq' (fnonneg m q)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma hnonneg (m : Model Ω) (q : ℝ) : 0 ≤ highCDF m q := ENNReal.toReal_nonneg
private lemma lnonneg (m : Model Ω) (q : ℝ) : 0 ≤ lowCDF m q := ENNReal.toReal_nonneg
private lemma hone (m : Model Ω) (q : ℝ) : highCDF m q ≤ 1 := by
  exact measureReal_le_one (μ := m.highLaw) (s := {ω | m.privateBelief 0 ω ≤ q})
private lemma lone (m : Model Ω) (q : ℝ) : lowCDF m q ≤ 1 := by
  exact measureReal_le_one (μ := m.lowLaw) (s := {ω | m.privateBelief 0 ω ≤ q})

private lemma diff_mono (hc : ContinuousPrivateCDFs m) (hb : BayesConsistentPrivateBeliefs m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    lowCDF m x - highCDF m x ≤ lowCDF m y - highCDF m y := by
  have hI := intervalIntegral.integral_add_adjacent_intervals
    ((fcont hc).intervalIntegrable 0 x (μ := volume))
    ((fcont hc).intervalIntegrable x y)
  have hJ := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := unconditionalCDF m x) (μ := volume))
    ((fcont hc).intervalIntegrable x y) (fun z hz => fmono m hz.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hJ
  obtain ⟨a,b⟩ := hb.2 x ⟨hx, by linarith⟩
  obtain ⟨c,d⟩ := hb.2 y ⟨hx.trans hxy, by linarith⟩
  linarith [mul_nonneg (show 0 ≤ 1 - 2*y by linarith) (sub_nonneg.mpr (fmono m hxy))]

private lemma small_gap (hb : BayesConsistentPrivateBeliefs m) {q : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1/4) : highCDF m q ≤ lowCDF m q / 2 := by
  obtain ⟨u,-,v⟩ := low_bounds hb hq (by linarith)
  linarith [mul_le_mul_of_nonneg_right hq' (fnonneg m q)]

private lemma rad_gap {H L b : ℝ} (hH : 0 ≤ H) (hL : 0 < L)
    (hl : L ≤ 1) (hb : 0 < b) (hd : b*L ≤ L - H) :
    Real.sqrt (H * L) + Real.sqrt ((1-H)*(1-L)) ≤ 1 - b^2 / 8 * L := by
  have h : H ≤ L := by nlinarith
  have hs := Real.sq_sqrt hH
  have ht := Real.sq_sqrt hL.le
  have hu := Real.sq_sqrt (sub_nonneg.mpr (h.trans hl))
  have hv := Real.sq_sqrt (sub_nonneg.mpr hl)
  have hp := Real.sqrt_pos.mpr hL
  have hs' : b/2 * Real.sqrt L ≤ Real.sqrt L - Real.sqrt H := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← pow_two, ht]
    nlinarith [sq_nonneg (Real.sqrt L - Real.sqrt H)]
  have he := pow_le_pow_left₀ (by positivity) hs' 2
  rw [mul_pow, ht] at he
  rw [Real.sqrt_mul hH, Real.sqrt_mul (sub_nonneg.mpr (h.trans hl))]
  linarith [sq_nonneg (Real.sqrt (1-H) - Real.sqrt (1-L))]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ c : ℝ, 0 < c → c < δ → ∀ μ : ℝ, c ≤ μ → μ ≤ 1 - c →
        Real.sqrt (highCDF m μ * lowCDF m μ) +
            Real.sqrt ((1 - highCDF m μ) * (1 - lowCDF m μ)) ≤
          1 - κ * Real.rpow c α := by
  obtain ⟨ha, a, A, δ, hA, -, hδ, ht⟩ := htail
  let d := min (δ/2) (1/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd4 : d ≤ 1/4 := min_le_right _ _
  have lower (x : ℝ) (hx : 0 < x) (hxd : x ≤ d) : a * Real.rpow x α ≤ lowCDF m x :=
    ((ht x hx (hxd.trans_lt hd')).1).trans (low_bounds hbayes hx (by linarith)).1
  let b := lowCDF m d / 2
  have hb : 0 < b := half_pos (lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos hd α)) (lower d hd le_rfl))
  have hb' : b ≤ 1/2 := by unfold b; linarith [lone m d]
  refine ⟨b^2 / 8 * a, d, by positivity, hd, ?_⟩
  intro c hc hcd
  have half (q : ℝ) (hcq : c ≤ q) (hq : q ≤ 1/2) :
      Real.sqrt (highCDF m q * lowCDF m q) +
        Real.sqrt ((1-highCDF m q)*(1-lowCDF m q)) ≤ 1 - b^2 / 8 * a * Real.rpow c α := by
    have hL := (lower c hc hcd.le).trans (lmono m hcq)
    have hpos := lt_of_lt_of_le (mul_pos hA (Real.rpow_pos_of_pos hc α)) hL
    have hgap : b * lowCDF m q ≤ lowCDF m q - highCDF m q := by
      rcases le_total q d with h | h
      · linarith [small_gap hbayes (hc.trans_le hcq) (h.trans hd4),
          mul_le_mul_of_nonneg_right hb' hpos.le]
      · have hi := diff_mono hcont hbayes hd.le h hq
        have hj := mul_le_of_le_one_right hb.le (lone m q)
        unfold b at hj ⊢
        linarith [small_gap hbayes hd hd4]
    refine (rad_gap (hnonneg m q) hpos (lone m q) hb hgap).trans ?_
    linarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ b^2 / 8)]
  intro μ hμ hμ'
  rcases le_total μ (1/2) with h|h
  · exact half μ hμ h
  have hi := half (1-μ) (by linarith) (by linarith)
  have hh := hsymm μ ⟨by linarith, by linarith⟩
  have hl := hsymm (1-μ) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel] at hl
  rw [show highCDF m (1-μ) = 1 - lowCDF m μ by linarith,
      show lowCDF m (1-μ) = 1 - highCDF m μ by linarith,
      sub_sub_cancel, sub_sub_cancel, mul_comm (lowCDF m μ), mul_comm (1-lowCDF m μ), add_comm] at hi
  exact hi
