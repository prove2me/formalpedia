-- Prove2me | solution 1 for ParSparseBlossom.claim_S8_parameters
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:47.502035+00:00
-- url     : https://prove2.me/submissions/e790c891-528b-4991-803b-b9e0f5f0f41c

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

lemma S8aux_fK_nonneg (k : ℕ) : 0 ≤ fKlogK k := by
  unfold fKlogK
  exact mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)

lemma S8aux_fK_le_sq (k : ℕ) : fKlogK k ≤ (k:ℝ)^2 := by
  unfold fKlogK
  have h := Real.log_le_self (Nat.cast_nonneg (α := ℝ) k)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma S8aux_fK_succ_sub (k : ℕ) : Real.log ((k:ℝ)+1) ≤ fKlogK (k+1) - fKlogK k := by
  unfold fKlogK
  push_cast
  have h1 : Real.log k ≤ Real.log ((k:ℝ)+1) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg hk (sub_nonneg.mpr h1)]

lemma S8aux_fK_succ_sub_two (k : ℕ) (hk : 1 ≤ k) :
    2 * Real.log 2 ≤ fKlogK (k+1) - fKlogK k := by
  unfold fKlogK
  push_cast
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hB : (2:ℝ) ≤ (1 + 1/(k:ℝ))^k := by
    have hinv : (0:ℝ) ≤ 1/(k:ℝ) := by positivity
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(k:ℝ) by linarith) k
    have h2 : (k:ℝ) * (1/(k:ℝ)) = 1 := by field_simp
    linarith
  have hlog1 : Real.log 2 ≤ (k:ℝ) * Real.log (1 + 1/(k:ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by norm_num) hB
  have hlog2 : Real.log (1 + 1/(k:ℝ)) = Real.log ((k:ℝ)+1) - Real.log k := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog3 : Real.log 2 ≤ Real.log ((k:ℝ)+1) := Real.log_le_log (by norm_num) (by linarith)
  rw [hlog2] at hlog1
  nlinarith

lemma S8aux_rpow_mono {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) :
    lam ^ fKlogK k ≤ lam ^ fKlogK (k+1) := by
  apply Real.rpow_le_rpow_of_exponent_le hlam
  have h1 := S8aux_fK_succ_sub k
  have h2 : 0 ≤ Real.log ((k:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith

lemma S8aux_rpow_step {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) (hk : 1 ≤ k) :
    lam * lam ^ fKlogK k ≤ lam ^ fKlogK (k+1) := by
  have h2 := S8aux_fK_succ_sub_two k hk
  have hl2 : (1:ℝ) ≤ 2 * Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlam0 : 0 < lam := by linarith
  calc lam * lam ^ fKlogK k = lam ^ (1 + fKlogK k) := by rw [Real.rpow_add hlam0, Real.rpow_one]
    _ ≤ lam ^ fKlogK (k+1) := Real.rpow_le_rpow_of_exponent_le hlam (by linarith)

lemma S8aux_rpow_ratio {lam : ℝ} (hlam : 1 < lam) (k : ℕ) :
    lam ^ fKlogK k / lam ^ fKlogK (k+1) ≤ 1 / ((k:ℝ)+1) ^ Real.log lam := by
  have hlam0 : 0 < lam := by linarith
  rw [← Real.rpow_sub hlam0]
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  calc lam ^ (fKlogK k - fKlogK (k+1)) ≤ lam ^ (- Real.log ((k:ℝ)+1)) :=
        Real.rpow_le_rpow_of_exponent_le hlam.le (by linarith [S8aux_fK_succ_sub k])
    _ = 1 / ((k:ℝ)+1) ^ Real.log lam := by
        rw [Real.rpow_def_of_pos hlam0, Real.rpow_def_of_pos hk1, one_div, ← Real.exp_neg]
        ring_nf

lemma S8aux_summable_tail {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ s) := by
  have h := (Real.summable_one_div_nat_rpow (p := s)).mpr hs
  have h2 := (summable_nat_add_iff 2).mpr h
  refine h2.congr (fun n => ?_)
  push_cast
  ring_nf

lemma S8aux_zeta_sub_one {s : ℝ} (hs : 1 < s) :
    zetaR s - 1 = ∑' n : ℕ, 1 / ((n:ℝ) + 2) ^ s := by
  have h1 : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ s) := by
    have h := (Real.summable_one_div_nat_rpow (p := s)).mpr hs
    have h2 := (summable_nat_add_iff 1).mpr h
    refine h2.congr (fun n => ?_)
    push_cast
    ring_nf
  unfold zetaR
  rw [h1.tsum_eq_zero_add]
  have h3 : (∑' b : ℕ, 1 / (((b + 1 : ℕ) : ℝ) + 1) ^ s) = ∑' n : ℕ, 1 / ((n:ℝ) + 2) ^ s := by
    congr 1
    funext n
    push_cast
    ring_nf
  rw [h3]
  simp

lemma S8aux_gE_eq (wmax β γ lam : ℝ) (k : ℕ) (φ : ℝ) :
    gE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k φ =
      (φ + 2) * (γ * lam ^ fKlogK k) /
        ((φ + 1) * (γ * lam ^ fKlogK k) + φ * (β * lam ^ fKlogK (k+1))) := by
  simp only [gE, dEasym, bEasym, sub_add_cancel, add_sub_cancel_right]

lemma S8aux_gV_eq (β γ lam : ℝ) (k : ℕ) (φ : ℝ) :
    gV (dVasym γ lam) (bVasym β lam) k φ =
      (φ + 2) * (γ * lam ^ fKlogK k) /
        ((φ + 1) * (γ * lam ^ fKlogK k) + φ * (β * lam ^ fKlogK (k+1))) := by
  simp only [gV, dVasym, bVasym]

lemma S8aux_phiV_eq (wmax β γ lam : ℝ) :
    phiV (dVasym γ lam) (bVasym β lam) = phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) := by
  have : gV (dVasym γ lam) (bVasym β lam) = gE wmax (dEasym γ lam wmax) (bEasym β lam wmax) := by
    funext k φ
    rw [S8aux_gE_eq, S8aux_gV_eq]
  unfold phiV phiE
  rw [this]

lemma S8aux_g_bound {β γ lam : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hlam : 1 < lam) (k : ℕ) {φ : ℝ}
    (hφ1 : 1/2 ≤ φ) (hφ2 : φ ≤ 1) :
    0 ≤ (φ + 2) * (γ * lam ^ fKlogK k) /
        ((φ + 1) * (γ * lam ^ fKlogK k) + φ * (β * lam ^ fKlogK (k+1))) ∧
    (φ + 2) * (γ * lam ^ fKlogK k) /
        ((φ + 1) * (γ * lam ^ fKlogK k) + φ * (β * lam ^ fKlogK (k+1)))
      ≤ 6 * (γ / β) * (1 / ((k:ℝ)+1) ^ Real.log lam) := by
  have hlam0 : 0 < lam := by linarith
  have hX0 : 0 < lam ^ fKlogK k := Real.rpow_pos_of_pos hlam0 _
  have hY0 : 0 < lam ^ fKlogK (k+1) := Real.rpow_pos_of_pos hlam0 _
  have hr := S8aux_rpow_ratio hlam k
  set X := lam ^ fKlogK k with hX
  set Y := lam ^ fKlogK (k+1) with hY
  have hγX : 0 < γ * X := mul_pos hγ hX0
  have hβY : 0 < β * Y := mul_pos hβ hY0
  have hφ0 : 0 < φ := by linarith
  have hD : 0 < (φ + 1) * (γ * X) + φ * (β * Y) := by positivity
  constructor
  · apply div_nonneg _ hD.le
    positivity
  · calc (φ + 2) * (γ * X) / ((φ + 1) * (γ * X) + φ * (β * Y))
          ≤ (6 * (γ * X)) / (β * Y) := by
            rw [div_le_div_iff₀ hD hβY]
            nlinarith [mul_pos hγX hβY, mul_pos hγX hγX,
              mul_nonneg (by linarith : (0:ℝ) ≤ 5 * φ - 2) (mul_pos hγX hβY).le,
              mul_nonneg (by linarith : (0:ℝ) ≤ φ + 1) (mul_pos hγX hγX).le]
        _ = 6 * (γ / β) * (X / Y) := by field_simp
        _ ≤ 6 * (γ / β) * (1 / ((k:ℝ)+1) ^ Real.log lam) := by
            apply mul_le_mul_of_nonneg_left hr
            positivity

lemma S8aux_phi_main {wmax β γ lam : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hlam : Real.exp 1 < lam)
    (hz : 12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1) (m : ℕ) :
    0 ≤ phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) ∧
      phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) ≤ 1/2 := by
  have he : (2:ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hlam1 : 1 < lam := by linarith
  have hs : 1 < Real.log lam := by rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hlam
  have hzb : 6 * (γ / β) * (zetaR (Real.log lam) - 1) ≤ 1/2 := by
    have : 12 * γ / β * (zetaR (Real.log lam) - 1) =
        2 * (6 * (γ / β) * (zetaR (Real.log lam) - 1)) := by ring
    linarith
  have hc0 : 0 ≤ 6 * (γ / β) := by positivity
  have hsumle : ∀ m : ℕ, ∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 2) ^ Real.log lam ≤
      zetaR (Real.log lam) - 1 := by
    intro m
    rw [S8aux_zeta_sub_one hs]
    exact (S8aux_summable_tail hs).sum_le_tsum _ (fun i _ => by positivity)
  have key : ∀ m : ℕ, 0 ≤ phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) ∧
      phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) ≤
        6 * (γ / β) * ∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 2) ^ Real.log lam := by
    intro m
    induction m with
    | zero => simp [phiPartial]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hP : phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) ≤ 1/2 := by
        nlinarith [mul_le_mul_of_nonneg_left (hsumle m) hc0]
      have hrec : phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1+1) =
          phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1) +
            gE wmax (dEasym γ lam wmax) (bEasym β lam wmax) (m+1)
              (1 - phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1)) := rfl
      obtain ⟨hg1, hg2⟩ := S8aux_g_bound hβ hγ hlam1 (m+1)
        (φ := 1 - phiPartial (gE wmax (dEasym γ lam wmax) (bEasym β lam wmax)) (m+1))
        (by linarith) (by linarith)
      rw [← S8aux_gE_eq] at hg1 hg2
      rw [hrec, Finset.sum_range_succ]
      have hcast : ((m+1 : ℕ) : ℝ) + 1 = (m:ℝ) + 2 := by push_cast; ring
      rw [hcast] at hg2
      constructor
      · linarith
      · have := mul_add (6 * (γ / β)) (∑ i ∈ Finset.range m, 1 / ((i:ℝ) + 2) ^ Real.log lam)
          (1 / ((m:ℝ) + 2) ^ Real.log lam)
        linarith
  obtain ⟨h1, h2⟩ := key m
  refine ⟨h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hsumle m) hc0]

lemma S8aux_item2 : ∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → 0 < γ → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      ∀ k : ℕ, 1 ≤ k →
        1 / 2 ≤ phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ∧
        phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ≤ 1 := by
  intro wmax β γ lam _ hβ hγ hlam hz k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h1, h2⟩ := S8aux_phi_main (wmax := wmax) hβ hγ hlam hz m
  unfold phiE phiSeq
  constructor <;> linarith

lemma S8aux_item3 : ∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      wmax < γ → 3 * γ / lam + 4 * β + 2 * wmax * lam ^ (-2 * Real.log 2) ≤ γ → 4 * γ < β * lam →
        ScaleSeq (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        (∀ k : ℕ, 1 ≤ k →
          4 * bEasym β lam wmax k + 3 * dEasym γ lam wmax k ≤ dEasym γ lam wmax (k + 1)) ∧
        CondS22 wmax (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        ScaleSeq (dVasym γ lam) (bVasym β lam) ∧ CondS26 (dVasym γ lam) (bVasym β lam) := by
  intro wmax β γ lam hw hβ hlam hz hwγ h215 h216
  have hγ : 0 < γ := by linarith
  have he : (2:ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hlam1 : 1 < lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hphi := S8aux_item2 wmax β γ lam hw hβ hγ hlam hz
  have hX0 : ∀ k : ℕ, 0 < lam ^ fKlogK k := fun k => Real.rpow_pos_of_pos hlam0 _
  have hX1 : ∀ k : ℕ, 1 ≤ lam ^ fKlogK k := fun k => Real.one_le_rpow hlam1.le (S8aux_fK_nonneg k)
  have hmono : ∀ k : ℕ, lam ^ fKlogK k ≤ lam ^ fKlogK (k+1) := fun k => S8aux_rpow_mono hlam1.le k
  have hstep : ∀ k : ℕ, 1 ≤ k → lam * lam ^ fKlogK k ≤ lam ^ fKlogK (k+1) :=
    fun k hk => S8aux_rpow_step hlam1.le k hk
  have hkey : ∀ k : ℕ, 1 ≤ k → 4 * (γ * lam ^ fKlogK k) < β * lam ^ fKlogK (k+1) := by
    intro k hk
    have h1 := hstep k hk
    have h2 := hX0 k
    calc 4 * (γ * lam ^ fKlogK k) = (4 * γ) * lam ^ fKlogK k := by ring
      _ < (β * lam) * lam ^ fKlogK k := mul_lt_mul_of_pos_right h216 h2
      _ = β * (lam * lam ^ fKlogK k) := by ring
      _ ≤ β * lam ^ fKlogK (k+1) := mul_le_mul_of_nonneg_left h1 hβ.le
  refine ⟨⟨fun k hk => ⟨?_, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩, ?_, ?_,
    ⟨fun k hk => ⟨?_, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [dEasym]
    have := mul_le_mul_of_nonneg_left (hmono k) hγ.le
    linarith
  · simp only [bEasym]
    have := mul_le_mul_of_nonneg_left (hmono (k+1)) hβ.le
    linarith
  · simp only [dEasym]
    have := mul_le_mul_of_nonneg_left (hX1 k) hγ.le
    linarith
  · simp only [dEasym, bEasym]
    have := hkey k hk
    nlinarith [mul_pos hγ (hX0 k)]
  · intro k hk
    simp only [dEasym, bEasym]
    have hY0 := hX0 (k+1)
    have h1 := hstep k hk
    have hZ : 1 ≤ lam ^ (-2 * Real.log 2) * lam ^ fKlogK (k+1) := by
      rw [← Real.rpow_add hlam0]
      apply Real.one_le_rpow hlam1.le
      have := S8aux_fK_succ_sub_two k hk
      have := S8aux_fK_nonneg k
      linarith
    have key := mul_le_mul_of_nonneg_right h215 hY0.le
    have h3 : 3 * γ * lam ^ fKlogK k ≤ 3 * γ / lam * lam ^ fKlogK (k+1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam0]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 3 * γ)]
    have h4 := mul_le_mul_of_nonneg_left hZ (by linarith : (0:ℝ) ≤ 2 * wmax)
    nlinarith
  · intro k hk
    have hφ := hphi k hk
    have e1 : dEasym γ lam wmax k + wmax = γ * lam ^ fKlogK k := by simp [dEasym]
    have e2 : bEasym β lam wmax k - wmax = β * lam ^ fKlogK (k+1) := by simp [bEasym]
    rw [e1, e2]
    have hX := hX0 k
    have hY := hX0 (k+1)
    have h4 := hkey k hk
    have hYb : 0 < β * lam ^ fKlogK (k+1) := mul_pos hβ hY
    have h5 := mul_le_mul_of_nonneg_right hφ.1 hYb.le
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      linarith
  · simp only [dVasym]
    exact mul_le_mul_of_nonneg_left (hmono k) hγ.le
  · simp only [bVasym]
    exact mul_le_mul_of_nonneg_left (hmono (k+1)) hβ.le
  · simp only [dVasym]; exact mul_pos hγ (hX0 k)
  · simp only [dVasym, bVasym]
    have := hkey k hk
    nlinarith [mul_pos hγ (hX0 k)]
  · intro k hk
    rw [S8aux_phiV_eq wmax]
    have hφ := hphi k hk
    have e1 : dVasym γ lam k = γ * lam ^ fKlogK k := rfl
    have e2 : bVasym β lam k = β * lam ^ fKlogK (k+1) := rfl
    rw [e1, e2]
    have hX := hX0 k
    have hY := hX0 (k+1)
    have h4 := hkey k hk
    have hYb : 0 < β * lam ^ fKlogK (k+1) := mul_pos hβ hY
    have h5 := mul_le_mul_of_nonneg_right hφ.1 hYb.le
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      linarith

lemma S8aux_summable_c : Summable (fun n : ℕ => fKlogK (n+2) / 2^(n+1)) := by
  have hs : Summable (fun n : ℕ => ((n:ℝ))^2 * (1/2:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have hs2 := ((summable_nat_add_iff 2).mpr hs).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs2
  · exact div_nonneg (S8aux_fK_nonneg _) (by positivity)
  · have h := S8aux_fK_le_sq (n+2)
    have hp : (0:ℝ) < (1/2)^(n+1) := by positivity
    calc fKlogK (n+2) / 2^(n+1) = fKlogK (n+2) * (1/2)^(n+1) := by rw [one_div_pow]; ring
      _ ≤ ((n+2:ℕ):ℝ)^2 * (1/2)^(n+1) := mul_le_mul_of_nonneg_right h hp.le
      _ = 2 * (((n + 2 : ℕ):ℝ)^2 * (1/2)^(n+2)) := by rw [pow_succ (1/2:ℝ) (n+1)]; ring

lemma S8aux_item1 : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k - 1), fKlogK (k - j) * 2 ^ j ≤ cKlogK * 2 ^ (k - 1) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_range_reflect (fun j => fKlogK (m + 1 - j) * (2:ℝ) ^ j) m]
  have h2 : ∀ j ∈ Finset.range m, (fun j => fKlogK (m + 1 - j) * (2:ℝ) ^ j) (m - 1 - j) =
      2 ^ m * (fKlogK (j + 2) / 2 ^ (j + 1)) := by
    intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    have e1 : m + 1 - (m - 1 - j) = j + 2 := by omega
    have e2 : (2:ℝ) ^ m = 2 ^ (m - 1 - j) * 2 ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    simp only []
    rw [e1, e2]
    field_simp
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  unfold cKlogK
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact S8aux_summable_c.sum_le_tsum _ (fun i _ => div_nonneg (S8aux_fK_nonneg _) (by positivity))

lemma S8aux_item5 : ∀ ξ A Δ wmin wmax : ℝ, 0 < ξ → 0 < A → 0 ≤ Δ → 0 < wmin → wmin ≤ wmax →
      1 / (ξ * A * (320 : ℝ) ^ (cKlogK * Δ) * (1 + 2 * (wmax / wmin) * (72 + 291)) ^ Δ) ≤
        pthS110 ξ A 320 cKlogK Δ (2 / wmin) (72 * wmax) (291 * wmax) wmax (fKlogK 1) := by
  intro ξ A Δ wmin wmax hξ hA hΔ hwmin hw
  have hf1 : fKlogK 1 = 0 := by simp [fKlogK]
  unfold pthS110
  rw [hf1, neg_zero, Real.rpow_zero]
  have hθ : 0 < wmax / wmin := div_pos (by linarith) hwmin
  have e : (1:ℝ) + 2 / wmin * (72 * wmax + (291 * wmax + wmax * 1) / 2) =
      1 + 436 * (wmax / wmin) := by
    field_simp; ring
  rw [e]
  have hP : 0 < ξ * A * (320:ℝ) ^ (cKlogK * Δ) := by positivity
  apply one_div_le_one_div_of_le
  · apply mul_pos hP; apply Real.rpow_pos_of_pos; linarith
  · apply mul_le_mul_of_nonneg_left _ hP.le
    apply Real.rpow_le_rpow (by linarith) (by linarith) hΔ

lemma S8aux_log320 : (721:ℝ)/125 ≤ Real.log 320 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp ((721:ℝ)/125) = Real.exp 1 ^ 5 * Real.exp (96/125) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [h1]
  have he := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h5 : Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := pow_le_pow_left₀ he0.le he.le 5
  have hb := Real.exp_bound (x := 96/125) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 10) (by norm_num)
  have hS := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hS
  norm_num at hS
  have hE0 : 0 < Real.exp (96/125) := Real.exp_pos _
  calc Real.exp 1 ^ 5 * Real.exp (96/125) ≤ 2.7182818286 ^ 5 * Real.exp (96/125) :=
        mul_le_mul_of_nonneg_right h5 hE0.le
    _ ≤ 2.7182818286 ^ 5 * (2.1554510385) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    _ ≤ 320 := by norm_num

lemma S8aux_term (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 ≤ r)
    (h : 1 ≤ r ^ 125 * (((m:ℝ) ^ 7) ^ 103)) : 1 / (m:ℝ) ^ ((721:ℝ)/125) ≤ r := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hy : 0 < (m:ℝ) ^ ((721:ℝ)/125) := Real.rpow_pos_of_pos hm0 _
  have hy125 : ((m:ℝ) ^ ((721:ℝ)/125)) ^ 125 = ((m:ℝ) ^ 7) ^ 103 := by
    rw [← Real.rpow_natCast ((m:ℝ) ^ ((721:ℝ)/125)) 125, ← Real.rpow_mul hm0.le, ← pow_mul]
    norm_num
  rw [div_le_iff₀ hy]
  have h2 : 1 ≤ (r * (m:ℝ) ^ ((721:ℝ)/125)) ^ 125 := by rw [mul_pow, hy125]; exact h
  exact (one_le_pow_iff_of_nonneg (by positivity) (by norm_num)).mp h2

lemma S8aux_zeta_num : zetaR (Real.log 320) - 1 ≤ 2/97 := by
  have hs0 := S8aux_log320
  have hs : 1 < Real.log 320 := by linarith
  rw [S8aux_zeta_sub_one hs]
  have hsum := S8aux_summable_tail hs
  rw [← hsum.sum_add_tsum_nat_add 20]
  have htail : ∑' i : ℕ, 1 / (((i + 20 : ℕ) : ℝ) + 2) ^ Real.log 320 ≤ 1 / (4 * 21^4) := by
    apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
    intro K
    have hterm : ∀ i : ℕ, 1 / (((i + 20 : ℕ) : ℝ) + 2) ^ Real.log 320 ≤
        1 / (4 * ((i:ℝ) + 21)^4) - 1 / (4 * (((i+1 : ℕ):ℝ) + 21)^4) := by
      intro i
      have hx : (1:ℝ) ≤ ((i + 20 : ℕ) : ℝ) + 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
      have h5 : ((((i + 20 : ℕ) : ℝ) + 2) ^ (5:ℕ)) ≤ (((i + 20 : ℕ) : ℝ) + 2) ^ Real.log 320 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
      have h6 : 1 / (((i + 20 : ℕ) : ℝ) + 2) ^ Real.log 320 ≤ 1 / (((i + 20 : ℕ) : ℝ) + 2) ^ (5:ℕ) :=
        one_div_le_one_div_of_le (by positivity) h5
      refine le_trans h6 ?_
      have e1 : ((i + 20 : ℕ) : ℝ) + 2 = (i:ℝ) + 22 := by push_cast; ring
      have e3 : ((i + 1 : ℕ) : ℝ) + 21 = (i:ℝ) + 22 := by push_cast; ring
      have e2 : (i:ℝ) + 21 = ((i:ℝ) + 22) - 1 := by ring
      rw [e1, e3, e2]
      have hm2 : (2:ℝ) ≤ (i:ℝ) + 22 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      generalize (i:ℝ) + 22 = m at hm2 ⊢
      have hm0 : m ≠ 0 := by intro h; rw [h] at hm2; norm_num at hm2
      have hm1 : m - 1 ≠ 0 := by intro h; have : m = 1 := by linarith
                                 rw [this] at hm2; norm_num at hm2
      have key : 1 / (4 * (m-1)^4) - 1 / (4 * m^4) - 1 / m^5 =
          (10*m^3 - 20*m^2 + 15*m - 4) / (4 * m^5 * (m-1)^4) := by
        field_simp; ring
      have hnum : 0 ≤ 10*m^3 - 20*m^2 + 15*m - 4 := by
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ m))
          (by linarith : (0:ℝ) ≤ m - 2)]
      have hpos : 0 < 4 * m^5 * (m-1)^4 := by
        have : 0 < m := by linarith
        have : 0 < m - 1 := by linarith
        positivity
      have := div_nonneg hnum hpos.le
      linarith
    calc ∑ i ∈ Finset.range K, 1 / (((i + 20 : ℕ) : ℝ) + 2) ^ Real.log 320
        ≤ ∑ i ∈ Finset.range K, (1 / (4 * ((i:ℝ) + 21)^4) - 1 / (4 * (((i+1 : ℕ):ℝ) + 21)^4)) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = 1 / (4 * (((0:ℕ):ℝ) + 21)^4) - 1 / (4 * (((K:ℕ):ℝ) + 21)^4) :=
          Finset.sum_range_sub' (fun i : ℕ => 1 / (4 * ((i:ℝ) + 21)^4)) K
      _ ≤ 1 / (4 * 21^4) := by
          have : 0 ≤ 1 / (4 * ((K:ℝ) + 21)^4) := by positivity
          push_cast; linarith
  have hhead : ∑ i ∈ Finset.range 20, 1 / ((i:ℝ) + 2) ^ Real.log 320 ≤
      ∑ i ∈ Finset.range 20, 1 / ((i:ℝ) + 2) ^ ((721:ℝ)/125) := by
    apply Finset.sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) hs0
  have hhead2 : ∑ i ∈ Finset.range 20, 1 / ((i:ℝ) + 2) ^ ((721:ℝ)/125) ≤
      18350968301/10^12+1769964692/10^12+336758038/10^12+92969612/10^12+32480566/10^12+13349793/10^12+6179837/10^12+3132776/10^12+1706083/10^12+984571/10^12+596050/10^12+375643/10^12+244982/10^12+164553/10^12+113406/10^12+79942/10^12+57490/10^12+42088/10^12+31309/10^12+23629/10^12 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have t2 := S8aux_term 2 (by norm_num) (18350968301/10^12) (by norm_num) (by norm_num)
    norm_num at t2
    have t3 := S8aux_term 3 (by norm_num) (1769964692/10^12) (by norm_num) (by norm_num)
    norm_num at t3
    have t4 := S8aux_term 4 (by norm_num) (336758038/10^12) (by norm_num) (by norm_num)
    norm_num at t4
    have t5 := S8aux_term 5 (by norm_num) (92969612/10^12) (by norm_num) (by norm_num)
    norm_num at t5
    have t6 := S8aux_term 6 (by norm_num) (32480566/10^12) (by norm_num) (by norm_num)
    norm_num at t6
    have t7 := S8aux_term 7 (by norm_num) (13349793/10^12) (by norm_num) (by norm_num)
    norm_num at t7
    have t8 := S8aux_term 8 (by norm_num) (6179837/10^12) (by norm_num) (by norm_num)
    norm_num at t8
    have t9 := S8aux_term 9 (by norm_num) (3132776/10^12) (by norm_num) (by norm_num)
    norm_num at t9
    have t10 := S8aux_term 10 (by norm_num) (1706083/10^12) (by norm_num) (by norm_num)
    norm_num at t10
    have t11 := S8aux_term 11 (by norm_num) (984571/10^12) (by norm_num) (by norm_num)
    norm_num at t11
    have t12 := S8aux_term 12 (by norm_num) (596050/10^12) (by norm_num) (by norm_num)
    norm_num at t12
    have t13 := S8aux_term 13 (by norm_num) (375643/10^12) (by norm_num) (by norm_num)
    norm_num at t13
    have t14 := S8aux_term 14 (by norm_num) (244982/10^12) (by norm_num) (by norm_num)
    norm_num at t14
    have t15 := S8aux_term 15 (by norm_num) (164553/10^12) (by norm_num) (by norm_num)
    norm_num at t15
    have t16 := S8aux_term 16 (by norm_num) (113406/10^12) (by norm_num) (by norm_num)
    norm_num at t16
    have t17 := S8aux_term 17 (by norm_num) (79942/10^12) (by norm_num) (by norm_num)
    norm_num at t17
    have t18 := S8aux_term 18 (by norm_num) (57490/10^12) (by norm_num) (by norm_num)
    norm_num at t18
    have t19 := S8aux_term 19 (by norm_num) (42088/10^12) (by norm_num) (by norm_num)
    norm_num at t19
    have t20 := S8aux_term 20 (by norm_num) (31309/10^12) (by norm_num) (by norm_num)
    norm_num at t20
    have t21 := S8aux_term 21 (by norm_num) (23629/10^12) (by norm_num) (by norm_num)
    norm_num at t21
    linarith
  linarith

lemma S8aux_fK_le (j a : ℕ) (hj : 0 < j) :
    fKlogK j ≤ (j:ℝ) * (a * 0.6931471808 + ((j:ℝ) / 2^a - 1)) := by
  unfold fKlogK
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (j:ℝ) / 2^a by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have h3 : Real.log j ≤ a * 0.6931471808 + ((j:ℝ) / 2^a - 1) := by nlinarith
  exact mul_le_mul_of_nonneg_left h3 hj0.le

lemma S8aux_G_step (n : ℕ) : fKlogK (n+2) / 2^(n+1) ≤
    ((n:ℝ)^2 + 6*n + 11)/2^n - (((n+1:ℕ):ℝ)^2 + 6*((n+1:ℕ):ℝ) + 11)/2^(n+1) := by
  have h := S8aux_fK_le_sq (n+2)
  have e : ((n:ℝ)^2 + 6*n + 11)/2^n - (((n+1:ℕ):ℝ)^2 + 6*((n+1:ℕ):ℝ) + 11)/2^(n+1) =
      (((n+2:ℕ):ℝ))^2 / 2^(n+1) := by
    push_cast; field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma S8aux_c_le : cKlogK ≤ 73/20 := by
  unfold cKlogK
  rw [← S8aux_summable_c.sum_add_tsum_nat_add 18]
  set G' : ℕ → ℝ := fun j => (((j + 18 : ℕ):ℝ)^2 + 6*((j+18:ℕ):ℝ) + 11)/2^(j+18) with hG'
  have htail : ∑' i : ℕ, fKlogK (i + 18 + 2) / 2 ^ (i + 18 + 1) ≤ ((18:ℝ)^2 + 6*18 + 11) / 2^18 := by
    apply Real.tsum_le_of_sum_range_le (fun n => div_nonneg (S8aux_fK_nonneg _) (by positivity))
    intro K
    have hG : ∀ i : ℕ, fKlogK (i + 18 + 2) / 2 ^ (i + 18 + 1) ≤ G' i - G' (i+1) := by
      intro i
      have h := S8aux_G_step (i + 18)
      have e1 : i + 1 + 18 = i + 18 + 1 := by ring
      rw [hG']
      simp only [e1]
      push_cast at h ⊢
      exact h
    calc ∑ i ∈ Finset.range K, fKlogK (i + 18 + 2) / 2 ^ (i + 18 + 1)
        ≤ ∑ i ∈ Finset.range K, (G' i - G' (i+1)) := Finset.sum_le_sum (fun i _ => hG i)
      _ = G' 0 - G' K := Finset.sum_range_sub' _ K
      _ ≤ ((18:ℝ)^2 + 6*18 + 11) / 2^18 := by
          have : 0 ≤ G' K := by rw [hG']; positivity
          have e0 : G' 0 = ((18:ℝ)^2 + 6*18 + 11) / 2^18 := by rw [hG']; norm_num
          linarith
  have hhead : ∑ i ∈ Finset.range 18, fKlogK (i + 2) / 2 ^ (i + 1) ≤ 73/20 - ((18:ℝ)^2 + 6*18 + 11) / 2^18 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have c2 := S8aux_fK_le 2 1 (by norm_num)
    norm_num at c2
    have c3 := S8aux_fK_le 3 2 (by norm_num)
    norm_num at c3
    have c4 := S8aux_fK_le 4 2 (by norm_num)
    norm_num at c4
    have c5 := S8aux_fK_le 5 2 (by norm_num)
    norm_num at c5
    have c6 := S8aux_fK_le 6 3 (by norm_num)
    norm_num at c6
    have c7 := S8aux_fK_le 7 3 (by norm_num)
    norm_num at c7
    have c8 := S8aux_fK_le 8 3 (by norm_num)
    norm_num at c8
    have c9 := S8aux_fK_le 9 3 (by norm_num)
    norm_num at c9
    have c10 := S8aux_fK_le 10 3 (by norm_num)
    norm_num at c10
    have c11 := S8aux_fK_le 11 3 (by norm_num)
    norm_num at c11
    have c12 := S8aux_fK_le 12 4 (by norm_num)
    norm_num at c12
    have c13 := S8aux_fK_le 13 4 (by norm_num)
    norm_num at c13
    have c14 := S8aux_fK_le 14 4 (by norm_num)
    norm_num at c14
    have c15 := S8aux_fK_le 15 4 (by norm_num)
    norm_num at c15
    have c16 := S8aux_fK_le 16 4 (by norm_num)
    norm_num at c16
    have c17 := S8aux_fK_le 17 4 (by norm_num)
    norm_num at c17
    have c18 := S8aux_fK_le 18 4 (by norm_num)
    norm_num at c18
    have c19 := S8aux_fK_le 19 4 (by norm_num)
    norm_num at c19
    linarith
  linarith

lemma S8aux_item4 : ∀ wmax : ℝ, 0 < wmax →
      Real.exp 1 < 320 ∧
      12 * (291 * wmax) / (72 * wmax) * (zetaR (Real.log 320) - 1) ≤ 1 ∧
      wmax < 291 * wmax ∧
      3 * (291 * wmax) / 320 + 4 * (72 * wmax) + 2 * wmax * (320 : ℝ) ^ (-2 * Real.log 2) ≤
        291 * wmax ∧
      4 * (291 * wmax) < 72 * wmax * 320 := by
  intro wmax hw
  have hw' : wmax ≠ 0 := ne_of_gt hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := Real.exp_one_lt_d9; linarith
  · have e : 12 * (291 * wmax) / (72 * wmax) = 291/6 := by field_simp; ring
    rw [e]
    have := S8aux_zeta_num
    linarith
  · linarith
  · have h1 : (320:ℝ) ^ (-2 * Real.log 2) ≤ (320:ℝ) ^ (-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := Real.log_two_gt_d9; linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : 2 * wmax * (320 : ℝ) ^ (-2 * Real.log 2) ≤ 2 * wmax * (320:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have : (320:ℝ)⁻¹ = 1/320 := by norm_num
    rw [this] at h2
    linarith
  · nlinarith

lemma S8aux_item6 : ∀ ξ wmin : ℝ, 1 ≤ ξ → ξ ≤ 10 → 0 < wmin →
      (7 : ℝ) * 10 ^ (-40 : ℤ) ≤
        pthS110 ξ (12 * Real.sqrt 3 * Real.pi) 320 cKlogK 3 (2 / wmin) (72 * (2 * wmin))
          (291 * (2 * wmin)) (2 * wmin) (fKlogK 1) := by
  intro ξ wmin hξ1 hξ2 hw
  have hf1 : fKlogK 1 = 0 := by simp [fKlogK]
  unfold pthS110
  rw [hf1, neg_zero, Real.rpow_zero]
  have e : (1:ℝ) + 2 / wmin * (72 * (2 * wmin) + (291 * (2 * wmin) + 2 * wmin * 1) / 2) = 873 := by
    field_simp; ring
  rw [e]
  have e3 : (873:ℝ) ^ (3:ℝ) = 873^3 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [e3]
  have hc := S8aux_c_le
  have hpow : (320:ℝ) ^ (cKlogK * 3) ≤ 3 * 10^27 := by
    calc (320:ℝ) ^ (cKlogK * 3) ≤ (320:ℝ) ^ ((219:ℝ)/20) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 3 * 10^27 := by
          have hy20 : ((320:ℝ) ^ ((219:ℝ)/20)) ^ 20 = ((320:ℝ)^3)^73 := by
            rw [← Real.rpow_natCast ((320:ℝ) ^ ((219:ℝ)/20)) 20, ← Real.rpow_mul (by norm_num),
              ← pow_mul]
            norm_num
          have h20 : ((320:ℝ) ^ ((219:ℝ)/20)) ^ 20 ≤ (3 * 10^27)^20 := by rw [hy20]; norm_num
          exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp h20
  have hsqrt : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi := Real.pi_lt_d4
  have hsq0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hP : 0 < (320:ℝ) ^ (cKlogK * 3) := by positivity
  have h1 : 12 * Real.sqrt 3 * Real.pi ≤ 12 * 1.7321 * 3.1416 := by nlinarith
  have h3 : 0 ≤ 12 * Real.sqrt 3 * Real.pi := by positivity
  have h2 : ξ * (12 * Real.sqrt 3 * Real.pi) ≤ 10 * (12 * 1.7321 * 3.1416) := by nlinarith
  have h4 : ξ * (12 * Real.sqrt 3 * Real.pi) * (320:ℝ) ^ (cKlogK * 3) ≤
      10 * (12 * 1.7321 * 3.1416) * (3 * 10^27) := mul_le_mul h2 hpow hP.le (by norm_num)
  have hden0 : 0 < ξ * (12 * Real.sqrt 3 * Real.pi) * (320:ℝ) ^ (cKlogK * 3) * 873^3 := by
    have : 0 < Real.sqrt 3 := by positivity
    positivity
  rw [le_div_iff₀ hden0]
  calc (7:ℝ) * 10 ^ (-40:ℤ) * (ξ * (12 * Real.sqrt 3 * Real.pi) * (320:ℝ) ^ (cKlogK * 3) * 873^3)
      ≤ 7 * 10 ^ (-40:ℤ) * (10 * (12 * 1.7321 * 3.1416) * (3 * 10^27) * 873^3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h4 (by norm_num)
    _ ≤ 1 := by norm_num

theorem solution :
    (∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k - 1), fKlogK (k - j) * 2 ^ j ≤ cKlogK * 2 ^ (k - 1)) ∧
    (∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → 0 < γ → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      ∀ k : ℕ, 1 ≤ k →
        1 / 2 ≤ phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ∧
        phiE wmax (dEasym γ lam wmax) (bEasym β lam wmax) k ≤ 1) ∧
    (∀ wmax β γ lam : ℝ, 0 < wmax → 0 < β → Real.exp 1 < lam →
      12 * γ / β * (zetaR (Real.log lam) - 1) ≤ 1 →
      wmax < γ → 3 * γ / lam + 4 * β + 2 * wmax * lam ^ (-2 * Real.log 2) ≤ γ → 4 * γ < β * lam →
        ScaleSeq (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        (∀ k : ℕ, 1 ≤ k →
          4 * bEasym β lam wmax k + 3 * dEasym γ lam wmax k ≤ dEasym γ lam wmax (k + 1)) ∧
        CondS22 wmax (dEasym γ lam wmax) (bEasym β lam wmax) ∧
        ScaleSeq (dVasym γ lam) (bVasym β lam) ∧ CondS26 (dVasym γ lam) (bVasym β lam)) ∧
    (∀ wmax : ℝ, 0 < wmax →
      Real.exp 1 < 320 ∧
      12 * (291 * wmax) / (72 * wmax) * (zetaR (Real.log 320) - 1) ≤ 1 ∧
      wmax < 291 * wmax ∧
      3 * (291 * wmax) / 320 + 4 * (72 * wmax) + 2 * wmax * (320 : ℝ) ^ (-2 * Real.log 2) ≤
        291 * wmax ∧
      4 * (291 * wmax) < 72 * wmax * 320) ∧
    (∀ ξ A Δ wmin wmax : ℝ, 0 < ξ → 0 < A → 0 ≤ Δ → 0 < wmin → wmin ≤ wmax →
      1 / (ξ * A * (320 : ℝ) ^ (cKlogK * Δ) * (1 + 2 * (wmax / wmin) * (72 + 291)) ^ Δ) ≤
        pthS110 ξ A 320 cKlogK Δ (2 / wmin) (72 * wmax) (291 * wmax) wmax (fKlogK 1)) ∧
    (∀ ξ wmin : ℝ, 1 ≤ ξ → ξ ≤ 10 → 0 < wmin →
      (7 : ℝ) * 10 ^ (-40 : ℤ) ≤
        pthS110 ξ (12 * Real.sqrt 3 * Real.pi) 320 cKlogK 3 (2 / wmin) (72 * (2 * wmin))
          (291 * (2 * wmin)) (2 * wmin) (fKlogK 1)) :=
  ⟨S8aux_item1, S8aux_item2, S8aux_item3, S8aux_item4, S8aux_item5, S8aux_item6⟩
