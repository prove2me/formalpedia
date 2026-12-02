-- Prove2me | solution 1 for GMRDiversity.lemma_2_small_w
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:11:58.923661+00:00
-- url     : https://prove2.me/submissions/2ff10d46-8696-40a4-945d-919ba068331e

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Definitions.hex_a0.hex_d3.Def_GMRDiversity_expectedHit
import Definitions.hex_d6.hex_ef.Def_GMRDiversity_genOnly

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

namespace Dev.Val

/-- the event "target already queried" -/
def Ev {n : ℕ} : Set (List (Cand n) × Bool) := {s | s.2 = true}

theorem roundStep_support_flag {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (t : ℕ)
    (s : List (Cand n) × Bool) (hs : s.2 = true) :
    (roundStep π x t s).toOuterMeasure Ev = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro s' hs'
  unfold roundStep at hs'
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hs'
  obtain ⟨a, -, z, -, P', -, rfl⟩ := hs'
  simp [Ev, hs]

theorem runLaw_succ {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T : ℕ) :
    runLaw π x (T + 1) = (runLaw π x T).bind (roundStep π x (T + 1)) := rfl

theorem outer_le_one {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, S.indicator p a ≤ ∑' a, p a := ENNReal.tsum_le_tsum (fun a => Set.indicator_le_self _ _ a)
    _ = 1 := p.tsum_coe

end Dev.Val
end GMRDiversity
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Val

namespace Dev.Go

noncomputable def pHit {n : ℕ} (x : V n) : ENNReal :=
  (genLaw x).toOuterMeasure {z | hit x z = true}

theorem pHit_eq {n : ℕ} (x : V n) : pHit x = ((2 : ENNReal) ^ n)⁻¹ := by
  unfold pHit genLaw
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun a : V n => (a, dot a x)) ⁻¹' {z | hit x z = true} = {x} := by
    ext a; simp [hit]
  rw [this]
  haveI : Fintype ({x} : Set (V n)) := Fintype.ofFinite _
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  simp [Fintype.card_fun, ZMod.card, ENNReal.div_eq_inv_mul]

theorem pHit_le_one {n : ℕ} (x : V n) : pHit x ≤ 1 := outer_le_one _ _

theorem roundStep_gen {n w : ℕ} (x : V n) (t : ℕ) (s : List (Cand n) × Bool) :
    roundStep (genOnly n w) x t s =
      (genLaw x).bind (fun z => PMF.pure (([] : List (Cand n)), s.2 || hit x z)) := by
  unfold roundStep genOnly
  simp [PMF.pure_bind, queryLaw, PMF.pure_map]

theorem step_mass {n w : ℕ} (x : V n) (t : ℕ) (s : List (Cand n) × Bool) :
    (roundStep (genOnly n w) x t s).toOuterMeasure Ev =
      pHit x + (1 - pHit x) * (Ev (n := n)).indicator (fun _ => (1 : ENNReal)) s := by
  by_cases hs : s.2 = true
  · have hmem : s ∈ (Ev (n := n)) := hs
    rw [roundStep_support_flag (genOnly n w) x t s hs, Set.indicator_of_mem hmem, mul_one,
      add_tsub_cancel_of_le (pHit_le_one x)]
  · have hmem : s ∉ (Ev (n := n)) := hs
    have hf : s.2 = false := by simpa using hs
    rw [Set.indicator_of_notMem hmem, mul_zero, add_zero, roundStep_gen,
      PMF.toOuterMeasure_bind_apply]
    unfold pHit
    rw [PMF.toOuterMeasure_apply]
    apply tsum_congr
    intro z
    simp only [PMF.toOuterMeasure_pure_apply, hf, Bool.false_or, Ev, Set.mem_setOf_eq,
      Set.indicator]
    by_cases hz : hit x z = true <;> simp [hz]

theorem mass_succ {n w : ℕ} (x : V n) (T : ℕ) :
    (runLaw (genOnly n w) x (T + 1)).toOuterMeasure Ev =
      pHit x + (1 - pHit x) * (runLaw (genOnly n w) x T).toOuterMeasure Ev := by
  rw [runLaw_succ, PMF.toOuterMeasure_bind_apply]
  simp_rw [step_mass, mul_add, ← mul_assoc]
  rw [ENNReal.tsum_add]
  have h1 : ∑' s, (runLaw (genOnly n w) x T) s * pHit x = pHit x := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 : ∑' s, (runLaw (genOnly n w) x T) s * (1 - pHit x) *
      (Ev (n := n)).indicator (fun _ => (1 : ENNReal)) s =
      (1 - pHit x) * (runLaw (genOnly n w) x T).toOuterMeasure Ev := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    by_cases hs : s ∈ (Ev (n := n)) <;> simp [Set.indicator, hs, mul_comm]
  rw [h1, h2]

theorem mass_real {n w : ℕ} (x : V n) (T : ℕ) :
    1 - ((runLaw (genOnly n w) x T).toOuterMeasure Ev).toReal = (1 - ((2 : ℝ) ^ n)⁻¹) ^ T := by
  induction T with
  | zero =>
    have : (runLaw (genOnly n w) x 0).toOuterMeasure Ev = 0 := by
      rw [show runLaw (genOnly n w) x 0 = PMF.pure ([], false) from rfl,
        PMF.toOuterMeasure_pure_apply]
      simp [Ev]
    rw [this]; simp
  | succ T ih =>
    rw [mass_succ]
    have hp : (pHit x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      rw [pHit_eq, ENNReal.toReal_inv]; simp
    have hfin : pHit x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pHit_le_one x)
    have hfin2 : (runLaw (genOnly n w) x T).toOuterMeasure Ev ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
    rw [ENNReal.toReal_add hfin (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) hfin2),
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (pHit_le_one x) ENNReal.one_ne_top, hp,
      ENNReal.toReal_one]
    rw [pow_succ, ← ih]
    ring

end Dev.Go

end GMRDiversity
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Val GMRDiversity.Dev.Go

theorem chk_lemma_2_small_w (n w : ℕ) :
    (genOnly n w).RetainsQueried ∧
    (∀ T : ℕ, value (genOnly n w) T = 1 - (1 - ((2 : ℝ) ^ n)⁻¹) ^ T) ∧
    expectedHit (genOnly n w) = 2 ^ n ∧
    (w ≤ 4 → (2 : ℝ) ^ n ≤ 16 * 2 ^ (n - w)) ∧
    2 / 3 ≤ value (genOnly n w) (3 * 2 ^ n) := by
  have hval : ∀ T : ℕ, value (genOnly n w) T = 1 - (1 - ((2 : ℝ) ^ n)⁻¹) ^ T := by
    intro T
    unfold value
    have : ∀ x : V n, ((runLaw (genOnly n w) x T).toOuterMeasure {s | s.2 = true}).toReal =
        1 - (1 - ((2 : ℝ) ^ n)⁻¹) ^ T := by
      intro x
      have := mass_real (w := w) x T
      show ((runLaw (genOnly n w) x T).toOuterMeasure Ev).toReal = _
      linarith
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨?_, hval, ?_, ?_, ?_⟩
  · intro t P a z r P' hP'
    simp only [genOnly, PMF.support_pure, Set.mem_singleton_iff] at hP'
    subst hP'
    exact List.nil_subperm
  · unfold expectedHit
    simp_rw [hval, sub_sub_cancel]
    have h0 : (1 - ((2 : ℝ) ^ n)⁻¹) ≥ 0 := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    simp_rw [ENNReal.ofReal_pow h0]
    rw [ENNReal.tsum_geometric]
    have : ENNReal.ofReal (1 - ((2 : ℝ) ^ n)⁻¹) = 1 - ((2 : ENNReal) ^ n)⁻¹ := by
      have e : ((2 : ENNReal) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity)]
        simp [ENNReal.ofReal_pow]
      rw [e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    rw [this]
    have hle : ((2 : ENNReal) ^ n)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, inv_inv]
  · intro hw
    have : 2 ^ n ≤ 16 * 2 ^ (n - w) := by
      by_cases h : w ≤ n
      · calc 2 ^ n = 2 ^ w * 2 ^ (n - w) := by rw [← pow_add]; congr 1; omega
          _ ≤ 16 * 2 ^ (n - w) := by
            apply Nat.mul_le_mul_right
            calc 2 ^ w ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hw
              _ = 16 := by norm_num
      · have h2 : n - w = 0 := by omega
        rw [h2]
        have : 2 ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this.trans (by norm_num)
    exact_mod_cast this
  · rw [hval]
    set N : ℝ := 2 ^ n with hN
    have hN1 : (1 : ℝ) ≤ N := one_le_pow₀ (by norm_num)
    have hNpos : 0 < N := by linarith
    have h1 : (1 - N⁻¹) ≤ Real.exp (-N⁻¹) := by
      have := Real.add_one_le_exp (-N⁻¹); linarith
    have h0 : 0 ≤ 1 - N⁻¹ := by
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      linarith
    have h2 : (1 - N⁻¹) ^ (3 * 2 ^ n) ≤ Real.exp (-N⁻¹) ^ (3 * 2 ^ n) :=
      pow_le_pow_left₀ h0 h1 _
    have h3 : Real.exp (-N⁻¹) ^ (3 * 2 ^ n) = Real.exp (-3) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [← hN]
      field_simp
    have h4 : Real.exp (-3) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by norm_num)
      have := Real.add_one_le_exp 3
      linarith
    linarith

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_small_w := @GMRDiversity.chk_lemma_2_small_w
