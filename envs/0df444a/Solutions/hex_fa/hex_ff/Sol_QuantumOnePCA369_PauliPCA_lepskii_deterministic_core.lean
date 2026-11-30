-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_deterministic_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:15:09.956638+00:00
-- url     : https://prove2.me/submissions/5076cf6e-0a73-4e6e-bd3a-947c186c7047

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.LSaux
open QuantumOnePCA369.PauliPCA
theorem lepskii_select {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (t : ℕ → ℝ)
    (I istar i0 : ℕ) (ht : Monotone t) (hstar : istar ≤ I)
    (hgood : ∀ i, istar ≤ i → i ≤ I → dist (Xh i) T ≤ 4 * t i)
    (hi0 : ∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * t i)
    (hmin : ∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * t i) :
    i0 ≤ istar ∧ dist (Xh i0) T ≤ 12 * t istar := by
  have hPstar : ∀ i, istar < i → i ≤ I → dist (Xh istar) (Xh i) ≤ 8 * t i := by
    intro i hi hiI
    have h1 := hgood istar le_rfl hstar
    have h2 := hgood i hi.le hiI
    have h3 : t istar ≤ t i := ht hi.le
    calc dist (Xh istar) (Xh i) ≤ dist (Xh istar) T + dist T (Xh i) := dist_triangle _ _ _
      _ = dist (Xh istar) T + dist (Xh i) T := by rw [dist_comm T]
      _ ≤ 8 * t i := by linarith
  have hle : i0 ≤ istar := by
    by_contra h
    push Not at h
    exact hmin istar h hPstar
  refine ⟨hle, ?_⟩
  have h1 := hgood istar le_rfl hstar
  have ht0 : 0 ≤ t istar := by
    have := dist_nonneg (x := Xh istar) (y := T); linarith
  rcases hle.lt_or_eq with hlt | heq
  · have h2 := hi0 istar hlt hstar
    calc dist (Xh i0) T ≤ dist (Xh i0) (Xh istar) + dist (Xh istar) T := dist_triangle _ _ _
      _ ≤ 12 * t istar := by linarith
  · rw [heq]; linarith
lemma clip_sq_le_scalar (μ x : ℝ) (hμ : 0 < μ) : clip μ x * clip μ x ≤ x * x := by
  unfold clip
  rcases le_or_gt x μ with h1 | h1
  · rcases le_or_gt (-μ) x with h2 | h2
    · rw [max_eq_left h2, min_eq_right h1]
    · rw [max_eq_right h2.le, min_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith), min_eq_left h1.le]; nlinarith
theorem clip_sq_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) : cfc (clip μ) X * cfc (clip μ) X ≤ X * X := by
  have hXs : IsSelfAdjoint X := hX
  have hc : Continuous (clip μ) := by
    unfold clip
    exact continuous_const.min (continuous_id.max continuous_const)
  have hco := hc.continuousOn (s := spectrum ℝ X)
  have e1 : cfc (clip μ) X * cfc (clip μ) X = cfc (fun x => clip μ x * clip μ x) X := by
    rw [cfc_mul (clip μ) (clip μ) X]
  have e2 : X * X = cfc (fun x : ℝ => x * x) X := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) X, cfc_id' ℝ X]
  rw [e1, e2]
  exact cfc_mono (fun x _ => clip_sq_le_scalar μ x hμ)
end QuantumOnePCA369.PauliPCA.LSaux
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.MUaux
theorem mu_choice (M L b2 bi2 : ℝ) (hM : 0 < M) (hL : 0 < L) (_hb : 0 ≤ b2) (hbi : b2 ≤ bi2)
    (hbi0 : 0 < bi2) :
    4 * Real.sqrt (M * bi2 / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M)
        + b2 / Real.sqrt (M * bi2 / L) ≤ 4 * Real.sqrt (bi2 * L / M) := by
  set μ := Real.sqrt (M * bi2 / L) with hμ
  set s := Real.sqrt (bi2 * L / M) with hs
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hμsq : μ ^ 2 = M * bi2 / L := Real.sq_sqrt (by positivity)
  have hssq : s ^ 2 = bi2 * L / M := Real.sq_sqrt (by positivity)
  have h1 : μ * L / M = s := by
    have hnn : 0 ≤ μ * L / M := by positivity
    have : (μ * L / M) ^ 2 = s ^ 2 := by
      rw [hssq, div_pow, mul_pow, hμsq]
      field_simp
    exact (pow_left_inj₀ hnn hs0 two_ne_zero).1 this
  have h2 : μ * s = bi2 := by
    have hnn : 0 ≤ μ * s := by positivity
    have : (μ * s) ^ 2 = bi2 ^ 2 := by
      rw [mul_pow, hμsq, hssq]; field_simp
    exact (pow_left_inj₀ hnn hbi0.le two_ne_zero).1 this
  have hbias : b2 / μ ≤ s := by
    rw [div_le_iff₀ hμ0]; nlinarith
  have hvar : Real.sqrt (2 * b2 * L / M) ≤ 3 / 2 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 2 * b2 * L / M ≤ 2 * (bi2 * L / M) := by
      rw [show 2 * b2 * L / M = 2 * (b2 * L / M) by ring]
      gcongr
    nlinarith [hssq]
  have hfirst : 4 * μ * L / (3 * M) = 4 / 3 * s := by
    rw [← h1]; field_simp
  rw [hfirst]
  nlinarith
theorem var_le_second_moment {d : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (_hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Y : Ω → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ ω, (Y ω).IsHermitian) :
    ∑ ω, p ω • ((Y ω - ∑ ω', p ω' • Y ω') * (Y ω - ∑ ω', p ω' • Y ω'))
      ≤ ∑ ω, p ω • (Y ω * Y ω) := by
  set m := ∑ ω', p ω' • Y ω' with hm
  have hmH : m.IsHermitian := by
    have : IsSelfAdjoint m := isSelfAdjoint_sum _ fun ω _ =>
      IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hY ω).isSelfAdjoint
    exact this
  have key : ∑ ω, p ω • ((Y ω - m) * (Y ω - m)) = ∑ ω, p ω • (Y ω * Y ω) - m * m := by
    have e : ∀ ω, p ω • ((Y ω - m) * (Y ω - m)) =
        p ω • (Y ω * Y ω) - (p ω • Y ω) * m - m * (p ω • Y ω) + p ω • (m * m) := by
      intro ω
      simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_smul, hp1, one_smul, ← hm]
    abel
  rw [key, sub_le_self_iff]
  have : m * m = star m * m := by rw [show star m = m from hmH]
  rw [this]; exact star_mul_self_nonneg _
end QuantumOnePCA369.PauliPCA.MUaux
namespace QuantumOnePCA369.PauliPCA.ISaux
theorem istar_le_two (bmin b2 : ℝ) (i : ℕ) (hpos : 0 < bmin) (hmin : bmin ≤ b2) (hge : b2 ≤ 2 ^ i * bmin)
    (hfirst : ∀ j, j < i → 2 ^ j * bmin < b2) : 2 ^ i * bmin ≤ 2 * b2 := by
  have hb0 : 0 ≤ b2 := by linarith
  rcases i with _ | j
  · simp; linarith
  · have h := hfirst j (Nat.lt_succ_self j)
    rw [pow_succ]
    nlinarith
theorem top_threshold (bmin bmax : ℝ) (hmin : 0 < bmin) (hle : bmin ≤ bmax) :
    bmax ≤ 2 ^ (⌈Real.logb 2 (bmax / bmin)⌉₊) * bmin := by
  have hq : 0 < bmax / bmin := div_pos (hmin.trans_le hle) hmin
  have h1 : bmax / bmin = (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hq).symm
  have h2 : (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (bmax / bmin)⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h2
  have h3 : bmax / bmin ≤ 2 ^ (⌈Real.logb 2 (bmax / bmin)⌉₊) := by
    calc bmax / bmin = (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) := h1
      _ ≤ _ := h2
  rwa [div_le_iff₀ hmin] at h3
end QuantumOnePCA369.PauliPCA.ISaux
namespace QuantumOnePCA369.PauliPCA.L32aux
theorem lepskii_core {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E)
    (M L bmin b2 : ℝ) (I i0 : ℕ) (hM : 0 < M) (hL : 0 < L) (hmin : 0 < bmin)
    (hlo : bmin ≤ b2) (hhi : b2 ≤ 2 ^ I * bmin)
    (hsucc : ∀ i, i ≤ I → dist (Xh i) T ≤
      4 * Real.sqrt (M * (2 ^ i * bmin) / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M)
        + b2 / Real.sqrt (M * (2 ^ i * bmin) / L))
    (hi0 : ∀ i, i0 < i → i ≤ I →
      dist (Xh i0) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M))
    (hmin0 : ∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I →
      dist (Xh j) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M)) :
    dist (Xh i0) T ≤ 12 * Real.sqrt (2 * b2 * L / M) := by
  classical
  have hex : ∃ i, b2 ≤ 2 ^ i * bmin := ⟨I, hhi⟩
  set istar := Nat.find hex with hdef
  have hstar_spec : b2 ≤ 2 ^ istar * bmin := Nat.find_spec hex
  have hstar_le : istar ≤ I := Nat.find_min' hex hhi
  have hfirst : ∀ j, j < istar → 2 ^ j * bmin < b2 := by
    intro j hj
    have := Nat.find_min hex hj
    push Not at this
    exact this
  set t : ℕ → ℝ := fun i => Real.sqrt ((2 ^ i * bmin) * L / M) with htdef
  have ht : Monotone t := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    have : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
    have h1 : 2 ^ i * bmin ≤ 2 ^ j * bmin := mul_le_mul_of_nonneg_right this hmin.le
    have h2 : 2 ^ i * bmin * L ≤ 2 ^ j * bmin * L := mul_le_mul_of_nonneg_right h1 hL.le
    exact div_le_div_of_nonneg_right h2 hM.le
  have hgood : ∀ i, istar ≤ i → i ≤ I → dist (Xh i) T ≤ 4 * t i := by
    intro i hi hiI
    have hb : b2 ≤ 2 ^ i * bmin := hstar_spec.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hmin.le)
    have := MUaux.mu_choice M L b2 (2 ^ i * bmin) hM hL (hmin.le.trans hlo) hb (by positivity)
    exact (hsucc i hiI).trans this
  obtain ⟨_, hsel⟩ := LSaux.lepskii_select Xh T t I istar i0 ht hstar_le hgood hi0 hmin0
  have hd := ISaux.istar_le_two bmin b2 istar hmin hlo hstar_spec hfirst
  have htstar : t istar ≤ Real.sqrt (2 * b2 * L / M) := by
    apply Real.sqrt_le_sqrt
    have h2 : 2 ^ istar * bmin * L ≤ 2 * b2 * L := mul_le_mul_of_nonneg_right hd hL.le
    exact div_le_div_of_nonneg_right h2 hM.le
  linarith
end QuantumOnePCA369.PauliPCA.L32aux
theorem solution :
    ∀ {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (M L bmin b2 : ℝ) (I i0 : ℕ), 0 < M → 0 < L → 0 < bmin → bmin ≤ b2 → b2 ≤ 2 ^ I * bmin → (∀ i, i ≤ I → dist (Xh i) T ≤ 4 * Real.sqrt (M * (2 ^ i * bmin) / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M) + b2 / Real.sqrt (M * (2 ^ i * bmin) / L)) → (∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M)) → (∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * Real.sqrt ((2 ^ i * bmin) * L / M)) → dist (Xh i0) T ≤ 12 * Real.sqrt (2 * b2 * L / M) := by
  intro E _ Xh T M L bmin b2 I i0 hM hL hmin hlo hhi hsucc hi0 hmin0
  exact QuantumOnePCA369.PauliPCA.L32aux.lepskii_core Xh T M L bmin b2 I i0 hM hL hmin hlo hhi hsucc hi0 hmin0
