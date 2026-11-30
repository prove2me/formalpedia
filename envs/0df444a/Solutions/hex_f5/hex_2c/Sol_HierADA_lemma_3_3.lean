-- Prove2me | solution 1 for HierADA.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:42:26.507297+00:00
-- url     : https://prove2.me/submissions/3a4f05ff-d980-4c50-9e39-5523ad47ae44

import Mathlib
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty
import Definitions.hex_ea.hex_f8.Def_HierADA_Phi
import Definitions.hex_c3.hex_7f.Def_HierADA_regWeights

set_option autoImplicit false

open Finset

namespace L336

/-- The clipped weights `(1/r) clip_{[0,8]}((τ/4) G_i + c)`. -/
noncomputable def cw (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) : Fin r → ℝ :=
  fun i => 1 / (r : ℝ) * min 8 (max 0 (τ / 4 * G i + c))

lemma cw_nonneg (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (i : Fin r) : 0 ≤ cw τ r G c i := by
  unfold cw
  apply mul_nonneg (by positivity)
  exact le_min (by norm_num) (le_max_left _ _)

lemma cw_le (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (i : Fin r) : cw τ r G c i ≤ 8 / r := by
  unfold cw
  rw [show (8 : ℝ) / r = 1 / r * 8 by ring]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

lemma cw_mono (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) {c c' : ℝ} (h : c ≤ c') (i : Fin r) :
    cw τ r G c i ≤ cw τ r G c' i := by
  unfold cw
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact min_le_min_left _ (max_le_max_left _ (by linarith))

lemma exists_c (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) : ∃ c, ∑ i, cw τ r G c i = 1 := by
  set M : ℝ := ∑ i, |τ / 4 * G i| + 8 with hM
  have hbd : ∀ i, |τ / 4 * G i| ≤ ∑ i, |τ / 4 * G i| := fun i =>
    single_le_sum (f := fun i => |τ / 4 * G i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hcont : Continuous fun c => ∑ i, cw τ r G c i := by
    unfold cw
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_const.min (continuous_const.max
        (continuous_const.add continuous_id)))
  have h0 : ∑ i, cw τ r G (-M) i = 0 := by
    apply sum_eq_zero; intro i _
    unfold cw
    have : τ / 4 * G i + -M ≤ 0 := by
      have := neg_abs_le (τ / 4 * G i); have := le_abs_self (τ / 4 * G i)
      have := hbd i; rw [hM]; linarith
    rw [max_eq_left this, min_eq_right (by norm_num)]; ring
  have h8 : ∑ i, cw τ r G M i = 8 := by
    have : ∀ i, cw τ r G M i = 8 / r := by
      intro i; unfold cw
      have : 8 ≤ τ / 4 * G i + M := by
        have := neg_abs_le (τ / 4 * G i); have := hbd i; rw [hM]; linarith
      rw [max_eq_right (by linarith), min_eq_left this]; ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hle : -M ≤ M := by
    have : 0 ≤ ∑ i, |τ / 4 * G i| := sum_nonneg fun _ _ => abs_nonneg _
    rw [hM]; linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (∑ i, cw τ r G (-M) i) (∑ i, cw τ r G M i) by
      rw [h0, h8]; constructor <;> norm_num)
  exact ⟨c, hc⟩

lemma cw_mem (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) (c : ℝ) (hsum : ∑ i, cw τ r G c i = 1) :
    cw τ r G c ∈ NondualOpt.cappedSimplex r 8 :=
  ⟨fun i => ⟨cw_nonneg τ r G c i, cw_le τ r G c i⟩, hsum⟩

/-- Strong concavity at the clipped weights. -/
lemma strong (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) (v : Fin r → ℝ) (hv : v ∈ NondualOpt.cappedSimplex r 8) :
    HierADA.objective τ r G v + (r : ℝ) / 2 * ∑ i, (v i - cw τ r G c i) ^ 2 ≤
      HierADA.objective τ r G (cw τ r G c) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set w := cw τ r G c with hw
  have hid : HierADA.objective τ r G w - HierADA.objective τ r G v -
      (r : ℝ) / 2 * ∑ i, (v i - w i) ^ 2 =
      ∑ i, -((τ / 4 * G i - r * w i + 1) * (v i - w i)) := by
    unfold HierADA.objective HierADA.penalty
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have hterm : ∀ i, (τ / 4 * G i - r * w i + 1) * (v i - w i) ≤ (1 - c) * (v i - w i) := by
    intro i
    have hrw : (r : ℝ) * w i = min 8 (max 0 (τ / 4 * G i + c)) := by
      rw [hw]; unfold cw; field_simp
    rw [hrw]
    have hv0 := (hv.1 i).1; have hv8 := (hv.1 i).2
    have hw0 := cw_nonneg τ r G c i; have hw8 := cw_le τ r G c i
    rw [← hw] at hw0 hw8
    set a := τ / 4 * G i + c with ha
    have : τ / 4 * G i - min 8 (max 0 a) + 1 = (a - min 8 (max 0 a)) + (1 - c) := by rw [ha]; ring
    rw [this, add_mul]
    suffices (a - min 8 (max 0 a)) * (v i - w i) ≤ 0 by linarith
    rcases le_or_gt a 0 with h | h
    · have hm : min 8 (max 0 a) = 0 := by rw [max_eq_left h]; norm_num
      have hwi : w i = 0 := by
        have : (r : ℝ) * w i = 0 := by rw [hrw, hm]
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exact h'
      rw [hm, hwi]; nlinarith
    rcases le_or_gt a 8 with h' | h'
    · rw [max_eq_right h.le, min_eq_right h']; simp
    · have hm : min 8 (max 0 a) = 8 := by rw [max_eq_right h.le, min_eq_left h'.le]
      have hwi : w i = 8 / r := by
        have : (r : ℝ) * w i = 8 := by rw [hrw, hm]
        field_simp; linarith
      rw [hm, hwi]
      have : v i - 8 / r ≤ 0 := by linarith
      nlinarith
  have hsumv : ∑ i, v i = 1 := hv.2
  have h2 : ∑ i, -((τ / 4 * G i - r * w i + 1) * (v i - w i)) ≥ 0 := by
    have : ∑ i, (τ / 4 * G i - r * w i + 1) * (v i - w i) ≤ ∑ i, (1 - c) * (v i - w i) :=
      sum_le_sum fun i _ => hterm i
    rw [← mul_sum, sum_sub_distrib, hsumv, hsum] at this
    rw [sum_neg_distrib]; linarith
  linarith

lemma maxim (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) (v : Fin r → ℝ) (hv : v ∈ NondualOpt.cappedSimplex r 8) :
    HierADA.objective τ r G v ≤ HierADA.objective τ r G (cw τ r G c) := by
  have := strong τ r hr G c hsum v hv
  have : 0 ≤ (r : ℝ) / 2 * ∑ i, (v i - cw τ r G c i) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

lemma regW_eq (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) (c : ℝ)
    (hsum : ∑ i, cw τ r G c i = 1) : HierADA.regWeights τ r G = cw τ r G c := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hex : ∃ w, w ∈ NondualOpt.cappedSimplex r 8 ∧ ∀ v ∈ NondualOpt.cappedSimplex r 8,
      HierADA.objective τ r G v ≤ HierADA.objective τ r G w :=
    ⟨cw τ r G c, cw_mem τ r G c hsum, maxim τ r hr G c hsum⟩
  have hspec := Classical.epsilon_spec hex
  have hW : HierADA.regWeights τ r G ∈ NondualOpt.cappedSimplex r 8 := hspec.1
  have hge : HierADA.objective τ r G (cw τ r G c) ≤
      HierADA.objective τ r G (HierADA.regWeights τ r G) := hspec.2 _ (cw_mem τ r G c hsum)
  have hs := strong τ r hr G c hsum _ hW
  have hz : ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 < (r : ℝ) / 2 * ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 :=
      mul_pos (by positivity) hcon
    linarith
  funext i
  have h0 : ∑ i, (HierADA.regWeights τ r G i - cw τ r G c i) ^ 2 = 0 :=
    le_antisymm hz (sum_nonneg fun _ _ => sq_nonneg _)
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
    (HierADA.regWeights τ r G i - cw τ r G c i))).mp h0 i (mem_univ i)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

lemma phi_eq (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) :
    HierADA.Phi τ r G = HierADA.objective τ r G (HierADA.regWeights τ r G) := by
  obtain ⟨c, hc⟩ := exists_c τ r hr G
  rw [regW_eq τ r hr G c hc]
  unfold HierADA.Phi
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, cw_mem τ r G c hc, rfl⟩, ?_⟩
  rintro y ⟨v, hv, rfl⟩
  exact maxim τ r hr G c hc v hv

lemma regW_mem (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G : Fin r → ℝ) :
    HierADA.regWeights τ r G ∈ NondualOpt.cappedSimplex r 8 := by
  obtain ⟨c, hc⟩ := exists_c τ r hr G
  rw [regW_eq τ r hr G c hc]; exact cw_mem τ r G c hc

lemma obj_add (τ : ℝ) (r : ℕ) (G g w : Fin r → ℝ) :
    HierADA.objective τ r (G + g) w = HierADA.objective τ r G w + τ / 4 * ∑ i, g i * w i := by
  unfold HierADA.objective
  simp only [Pi.add_apply, add_mul, sum_add_distrib]; ring

lemma part1 (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) (G g : Fin r → ℝ) :
    HierADA.Phi τ r (G + g) - HierADA.Phi τ r G ≤
      τ / 4 * ∑ i, HierADA.regWeights τ r G i * g i + τ ^ 2 / 32 * ‖g‖ ^ 2 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [phi_eq τ r hr, phi_eq τ r hr, obj_add]
  obtain ⟨c, hc⟩ := exists_c τ r hr G
  have hw' := regW_mem τ r hr (G + g)
  set w' := HierADA.regWeights τ r (G + g)
  have hs := strong τ r hr G c hc w' hw'
  rw [regW_eq τ r hr G c hc]
  set w := cw τ r G c
  have hterm : ∀ i, τ / 4 * g i * (w' i - w i) - (r : ℝ) / 2 * (w' i - w i) ^ 2 ≤
      τ ^ 2 / 32 * ‖g‖ ^ 2 / r := by
    intro i
    have hgi : g i ^ 2 ≤ ‖g‖ ^ 2 := by
      have h1 : |g i| ≤ ‖g‖ := by
        have := norm_le_pi_norm g i; rwa [Real.norm_eq_abs] at this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have key : τ ^ 2 * g i ^ 2 / (32 * r) - (τ / 4 * g i * (w' i - w i) -
        (r : ℝ) / 2 * (w' i - w i) ^ 2) = (r * (w' i - w i) - τ * g i / 4) ^ 2 / (2 * r) := by
      field_simp; ring
    have hnn : 0 ≤ (r * (w' i - w i) - τ * g i / 4) ^ 2 / (2 * r) := by positivity
    have : τ ^ 2 * g i ^ 2 / (32 * r) ≤ τ ^ 2 / 32 * ‖g‖ ^ 2 / r := by
      rw [div_le_div_iff₀ (by positivity) hrpos]
      have hm := mul_le_mul_of_nonneg_left hgi (by positivity : (0:ℝ) ≤ τ ^ 2 * r)
      nlinarith [hm]
    linarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hr' : (r : ℝ) * (τ ^ 2 / 32 * ‖g‖ ^ 2 / r) = τ ^ 2 / 32 * ‖g‖ ^ 2 := by
    field_simp
  rw [hr', sum_sub_distrib] at hsum
  have e1 : ∑ i, τ / 4 * g i * (w' i - w i) =
      τ / 4 * ∑ i, g i * w' i - τ / 4 * ∑ i, w i * g i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (r : ℝ) / 2 * (w' i - w i) ^ 2 = (r : ℝ) / 2 * ∑ i, (w' i - w i) ^ 2 := by
    rw [mul_sum]
  rw [e1, e2] at hsum
  linarith

lemma phi_zero (τ : ℝ) (r : ℕ) (hr : 1 ≤ r) : HierADA.Phi τ r 0 = 0 := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [phi_eq τ r hr]
  have hW := regW_mem τ r hr 0
  have hle : HierADA.objective τ r 0 (HierADA.regWeights τ r 0) ≤ 0 := by
    unfold HierADA.objective HierADA.penalty
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hunif : (fun _ : Fin r => 1 / (r : ℝ)) ∈ NondualOpt.cappedSimplex r 8 := by
    refine ⟨fun i => ⟨by positivity, ?_⟩, ?_⟩
    · exact div_le_div_of_nonneg_right (by norm_num) hrpos.le
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  obtain ⟨c, hc⟩ := exists_c τ r hr 0
  have hm := maxim τ r hr 0 c hc _ hunif
  rw [← regW_eq τ r hr 0 c hc] at hm
  have h0 : HierADA.objective τ r 0 (fun _ : Fin r => 1 / (r : ℝ)) = 0 := by
    unfold HierADA.objective HierADA.penalty; simp
  linarith

end L336

open L336 in
theorem solution (τ : ℝ) (hτ : 0 < τ) (r : ℕ) (hr : 1 ≤ r) :
    (∀ G g : Fin r → ℝ,
      HierADA.Phi τ r (G + g) - HierADA.Phi τ r G ≤
        τ / 4 * ∑ i, HierADA.regWeights τ r G i * g i + τ ^ 2 / 32 * ‖g‖ ^ 2) ∧
    ∀ (m : ℕ) (g : ℕ → Fin r → ℝ) (u : Fin r → ℝ), u ∈ NondualOpt.cappedSimplex r 8 →
      ∑ s ∈ Finset.range m,
          ∑ i, (u i - HierADA.regWeights τ r (∑ s' ∈ Finset.range s, g s') i) * g s i ≤
        4 * HierADA.penalty r u / τ + τ / 8 * ∑ s ∈ Finset.range m, ‖g s‖ ^ 2 := by
  refine ⟨part1 τ r hr, ?_⟩
  intro m g u hu
  set Gs : ℕ → Fin r → ℝ := fun s => ∑ s' ∈ Finset.range s, g s' with hGs
  have hstep : ∀ s, HierADA.Phi τ r (Gs (s + 1)) - HierADA.Phi τ r (Gs s) ≤
      τ / 4 * ∑ i, HierADA.regWeights τ r (Gs s) i * g s i + τ ^ 2 / 32 * ‖g s‖ ^ 2 := by
    intro s
    have : Gs (s + 1) = Gs s + g s := by simp only [hGs, sum_range_succ]
    rw [this]; exact part1 τ r hr _ _
  have htel := sum_le_sum fun s (_ : s ∈ range m) => hstep s
  rw [sum_range_sub (fun s => HierADA.Phi τ r (Gs s)), sum_add_distrib, ← mul_sum, ← mul_sum] at htel
  have hG0 : Gs 0 = 0 := by simp [hGs]
  rw [hG0, phi_zero τ r hr] at htel
  -- lower bound on Φ(G_m) by the reference vector
  have hlow : HierADA.objective τ r (Gs m) u ≤ HierADA.Phi τ r (Gs m) := by
    rw [phi_eq τ r hr]
    obtain ⟨c, hc⟩ := exists_c τ r hr (Gs m)
    rw [regW_eq τ r hr _ c hc]; exact maxim τ r hr _ c hc u hu
  have hobj : HierADA.objective τ r (Gs m) u =
      τ / 4 * ∑ s ∈ range m, ∑ i, g s i * u i - HierADA.penalty r u := by
    unfold HierADA.objective
    congr 2
    simp only [hGs, Finset.sum_apply, sum_mul]
    exact sum_comm
  rw [hobj] at hlow
  have hsplit : ∑ s ∈ range m, ∑ i, (u i - HierADA.regWeights τ r (Gs s) i) * g s i =
      ∑ s ∈ range m, ∑ i, g s i * u i -
        ∑ s ∈ range m, ∑ i, HierADA.regWeights τ r (Gs s) i * g s i := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun s _ => ?_
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  show ∑ s ∈ range m, ∑ i, (u i - HierADA.regWeights τ r (Gs s) i) * g s i ≤ _
  rw [hsplit]
  set A := ∑ s ∈ range m, ∑ i, g s i * u i
  set B := ∑ s ∈ range m, ∑ i, HierADA.regWeights τ r (Gs s) i * g s i
  set Cq := ∑ s ∈ range m, ‖g s‖ ^ 2
  have h4 : τ / 4 * A - HierADA.penalty r u ≤ τ / 4 * B + τ ^ 2 / 32 * Cq := by linarith
  have : A - B ≤ (4 * HierADA.penalty r u / τ + τ / 8 * Cq) := by
    have e : 4 * HierADA.penalty r u / τ + τ / 8 * Cq =
        (4 / τ) * (HierADA.penalty r u + τ ^ 2 / 32 * Cq) := by field_simp; ring
    rw [e, show A - B = (4 / τ) * (τ / 4 * A - τ / 4 * B) by field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact this
