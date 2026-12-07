-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_psi_sign_structure
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:06:01.144311+00:00
-- url     : https://prove2.me/submissions/5e98537b-3c56-44d3-ae0f-1863fb98cfb6

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- B2: sign/root structure of the branching mechanism `ψ` plus a linear
lower bound. CORRECTION to the decomposition's draft (a): the zero set of `ψ`
does NOT in general form an interval -- the Feller mechanism
`ψ(v) = -0.7 v + 0.45 v²` has `ψ 0 = ψ (14/9) = 0` but `ψ (7/9) < 0`.
What is true, and what step B3 needs, is that the SUBLEVEL sets `{ψ ≤ 0}`
and `{ψ < 0}` are intervals (convexity), that `{ψ ≤ 0}` and the zero set are
closed (continuity), and the linear lower bound
`ψ(v) ≥ -killing - |drift| * v - ν{z ≥ 1}`. -/
theorem solution (T : Mechanism.Parameters) :
    (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) ≤ 0) ∧
    (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) < 0) ∧
    IsClosed {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) ≤ 0} ∧
    IsClosed {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) = 0} ∧
    (∀ v : ℝ, 0 ≤ v →
      -(T.killing : ℝ) - |T.drift| * v - (T.jumps (Ici (1 : ℝ≥0))).toReal ≤
        Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)) := by
  obtain ⟨hint, hcontpsi, hconv⟩ :=
    Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have htoNN : Continuous Real.toNNReal := by
    rw [show Real.toNNReal = fun x : ℝ => ⟨max x 0, le_max_right x 0⟩ from rfl]
    exact Continuous.subtype_mk (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hcont : Continuous (fun v : ℝ => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)) :=
    hcontpsi.comp htoNN
  -- Convexity at an intermediate point, in `≤` form.
  have hle_of_convex : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) ≤ 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) ≤ 0 := by
    intro a b c ha0 hab hbc ha hc
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact ha
    rcases eq_or_lt_of_le hbc with rfl | hbc'
    · exact hc
    have hac : a < c := lt_trans hab' hbc'
    have hca : (0 : ℝ) < c - a := sub_pos.mpr hac
    have hne : c - a ≠ 0 := hca.ne'
    set t : ℝ := (b - a) / (c - a) with ht
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab'.le) hca.le
    have ht1 : t ≤ 1 := by
      rw [div_le_one hca]; linarith [hbc'.le]
    have ht0' : 0 ≤ 1 - t := by linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hb_eq : (1 - t) * a + t * c = b := by
      rw [ht]; field_simp; ring
    have h := hconv.2 (show a ∈ Ici (0 : ℝ) from ha0)
      (show c ∈ Ici (0 : ℝ) from le_trans ha0 (le_trans hab'.le hbc'.le))
      ht0' ht0 hsum
    simp only [smul_eq_mul] at h
    rw [hb_eq] at h
    have h1 : (1 - t) * Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0' ha
    have h2 : t * Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 hc
    linarith
  -- Convexity at an intermediate point, in strict form.
  have hlt_of_convex : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) < 0 →
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal b) < 0 := by
    intro a b c ha0 hab hbc ha hc
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact ha
    rcases eq_or_lt_of_le hbc with rfl | hbc'
    · exact hc
    have hac : a < c := lt_trans hab' hbc'
    have hca : (0 : ℝ) < c - a := sub_pos.mpr hac
    have hne : c - a ≠ 0 := hca.ne'
    set t : ℝ := (b - a) / (c - a) with ht
    have ht0 : 0 < t := div_pos (sub_pos.mpr hab') hca
    have ht1 : t < 1 := by
      rw [div_lt_one hca]; linarith [hbc']
    have ht0' : 0 < 1 - t := by linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hb_eq : (1 - t) * a + t * c = b := by
      rw [ht]; field_simp; ring
    have h := hconv.2 (show a ∈ Ici (0 : ℝ) from ha0)
      (show c ∈ Ici (0 : ℝ) from le_trans ha0 (le_trans hab'.le hbc'.le))
      ht0'.le ht0.le hsum
    simp only [smul_eq_mul] at h
    rw [hb_eq] at h
    have h1 : (1 - t) * Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal a) < 0 :=
      mul_neg_of_pos_of_neg ht0' ha
    have h2 : t * Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0.le hc.le
    linarith
  -- Closedness of the sublevel set and of the zero set, from continuity.
  have hclosed_le : IsClosed {v : ℝ | 0 ≤ v ∧
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) ≤ 0} := by
    have hset : {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) ≤ 0}
        = Ici (0 : ℝ) ∩ (fun v => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)) ⁻¹' (Iic 0) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
        Set.mem_Iic]
    rw [hset]
    exact isClosed_Ici.inter (isClosed_Iic.preimage hcont)
  have hclosed_eq : IsClosed {v : ℝ | 0 ≤ v ∧
      Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) = 0} := by
    have hset : {v : ℝ | 0 ≤ v ∧ Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v) = 0}
        = Ici (0 : ℝ) ∩ (fun v => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)) ⁻¹' {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  -- Finiteness of the large-jump mass, from `second_order_integrable`:
  -- on `{z ≥ 1}`, `min 1 z² = 1`.
  have hnu_fin : T.jumps (Ici (1 : ℝ≥0)) < ⊤ := by
    have hmin : ∀ z : ℝ≥0, z ∈ Ici (1 : ℝ≥0) →
        min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) = 1 := by
      intro z hz
      have hz1 : (1 : ℝ≥0∞) ≤ (z : ℝ≥0∞) := by exact_mod_cast hz
      have hz2 : (1 : ℝ≥0∞) ≤ (z : ℝ≥0∞) ^ (2 : ℕ) := by
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (2 : ℕ) := by simp
          _ ≤ (z : ℝ≥0∞) ^ (2 : ℕ) := pow_le_pow_left₀ zero_le_one hz1 2
      exact min_eq_left hz2
    have hle : (∫⁻ _ : ℝ≥0 in Ici (1 : ℝ≥0), (1 : ℝ≥0∞) ∂ T.jumps)
        ≤ ∫⁻ z : ℝ≥0, min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps := by
      calc (∫⁻ _ : ℝ≥0 in Ici (1 : ℝ≥0), (1 : ℝ≥0∞) ∂ T.jumps)
          = ∫⁻ z : ℝ≥0 in Ici (1 : ℝ≥0), min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps :=
            MeasureTheory.setLIntegral_congr_fun measurableSet_Ici (fun z hz => (hmin z hz).symm)
        _ ≤ ∫⁻ z : ℝ≥0, min (1 : ℝ≥0∞) ((z : ℝ≥0∞) ^ (2 : ℕ)) ∂ T.jumps :=
            MeasureTheory.setLIntegral_le_lintegral _ _
    have hmu : T.jumps (Ici (1 : ℝ≥0))
        = ∫⁻ _ : ℝ≥0 in Ici (1 : ℝ≥0), (1 : ℝ≥0∞) ∂ T.jumps := by
      rw [MeasureTheory.setLIntegral_const, one_mul]
    rw [hmu]
    exact lt_of_le_of_lt hle T.second_order_integrable
  -- The pointwise lower bound for the jump integrand, as an indicator.
  have hg_eq : (fun z : ℝ≥0 => if z < (1 : ℝ≥0) then (0 : ℝ) else (-1 : ℝ))
      = fun z => -((Ici (1 : ℝ≥0)).indicator (fun _ => (1 : ℝ)) z) := by
    funext z
    by_cases hz : z < 1
    · rw [if_pos hz]
      have hnot : z ∉ Ici (1 : ℝ≥0) := by
        simp only [Set.mem_Ici, not_le]; exact hz
      rw [Set.indicator_of_notMem hnot]; simp
    · rw [if_neg hz]
      have hmem : z ∈ Ici (1 : ℝ≥0) := not_lt.mp hz
      rw [Set.indicator_of_mem hmem]
  have hg_int : Integrable (fun z : ℝ≥0 => if z < (1 : ℝ≥0) then (0 : ℝ) else (-1 : ℝ))
      T.jumps := by
    rw [hg_eq]
    show Integrable (-(Ici (1 : ℝ≥0)).indicator (fun _ => (1 : ℝ))) T.jumps
    apply Integrable.neg
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ici]
    exact MeasureTheory.integrableOn_const (hs := hnu_fin.ne)
  have hg_val : (∫ z : ℝ≥0, (if z < (1 : ℝ≥0) then (0 : ℝ) else (-1 : ℝ)) ∂ T.jumps)
      = -(T.jumps (Ici (1 : ℝ≥0))).toReal := by
    rw [hg_eq]
    show (∫ z : ℝ≥0, -((Ici (1 : ℝ≥0)).indicator (fun _ => (1 : ℝ)) z) ∂ T.jumps) = _
    rw [integral_neg, MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ici]
    simp only [smul_eq_mul, mul_one]
    rfl
  refine ⟨fun a b c ha0 hab hbc ha hc => hle_of_convex ha0 hab hbc ha hc,
    fun a b c ha0 hab hbc ha hc => hlt_of_convex ha0 hab hbc ha hc,
    hclosed_le, hclosed_eq, ?_⟩
  intro v hv
  have hpoint : ∀ z : ℝ≥0,
      (if z < (1 : ℝ≥0) then (0 : ℝ) else (-1 : ℝ))
        ≤ Mechanism.jumpIntegrand (Real.toNNReal v) z := by
    intro z
    by_cases hz : z < 1
    · rw [if_pos hz]
      unfold Mechanism.jumpIntegrand
      rw [if_pos hz]
      have h := Real.add_one_le_exp (-(Real.toNNReal v : ℝ) * (z : ℝ))
      linarith
    · rw [if_neg hz]
      unfold Mechanism.jumpIntegrand
      rw [if_neg hz]
      have h := (Real.exp_pos (-(Real.toNNReal v : ℝ) * (z : ℝ))).le
      linarith
  have hint_lb : (∫ z : ℝ≥0, (if z < (1 : ℝ≥0) then (0 : ℝ) else (-1 : ℝ)) ∂ T.jumps)
      ≤ ∫ z : ℝ≥0, Mechanism.jumpIntegrand (Real.toNNReal v) z ∂ T.jumps :=
    MeasureTheory.integral_mono_ae hg_int (hint (Real.toNNReal v))
      (Filter.Eventually.of_forall hpoint)
  rw [hg_val] at hint_lb
  have hpsi_eq : Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal v)
      = -(T.killing : ℝ) - T.drift * v
        + (T.gaussianVariance : ℝ) * v ^ 2 / 2
        + ∫ z : ℝ≥0, Mechanism.jumpIntegrand (Real.toNNReal v) z ∂ T.jumps := by
    unfold Kyprianou.Ch10.Mechanism.psi
    simp only [Real.coe_toNNReal v hv]
  rw [hpsi_eq]
  have hdrift : -|T.drift| * v ≤ -T.drift * v :=
    mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self _)) hv
  have hgauss : (0 : ℝ) ≤ (T.gaussianVariance : ℝ) * v ^ 2 / 2 := by positivity
  linarith
