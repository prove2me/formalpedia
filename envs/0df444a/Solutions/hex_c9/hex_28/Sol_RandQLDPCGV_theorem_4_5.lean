-- Prove2me | solution 1 for RandQLDPCGV.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:34:09.063616+00:00
-- url     : https://prove2.me/submissions/2aef3723-eb67-4071-bd76-580f480f756b

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat
import Theorems.hex_42.hex_85.Thm_RandQLDPCGV_proposition_4_4
import Theorems.hex_c2.hex_d7.Thm_RandQLDPCGV_proposition_2_5

open RandQLDPCGV
namespace P32

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_self {ι : Type*} [Fintype ι] (v : QV p ι) : symp v v = 0 := by
  rw [symp_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_left {ι : Type*} [Fintype ι] (v : QV p ι) (hv : ∀ w, symp v w = 0) : v = 0 := by
  classical
  funext i
  have h1 := hv (Pi.single i (0, 1))
  have h2 := hv (Pi.single i (1, 0))
  rw [symp_single] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  ext
  · simpa using h1
  · simpa using h2

lemma symp_right {ι : Type*} [Fintype ι] (w : QV p ι) (hw : ∀ v, symp v w = 0) : w = 0 := by
  apply symp_left w
  intro v
  rw [symp_antisymm, hw v, neg_zero]

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma symplectic_injective {μ : Type*} [Fintype μ] (φ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) : Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply symp_right y
  intro u
  rw [← hφ u y, hy, map_zero]

lemma symplectic_comp {μ : Type*} [Fintype μ] (φ ψ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) (hψ : IsSymplectic ψ) : IsSymplectic (ψ ∘ₗ φ) := by
  intro u v
  simp only [LinearMap.comp_apply]
  rw [hψ, hφ]

/-- The symplectic transvection `x ↦ x + c ⟨w, x⟩ w`. -/
noncomputable def tv {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) :
    QV p μ →ₗ[ZMod p] QV p μ :=
  LinearMap.id + (c • (symp w : QV p μ →ₗ[ZMod p] ZMod p)).smulRight w

lemma tv_apply {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) (x : QV p μ) :
    tv w c x = x + (c * symp w x) • w := by
  simp [tv, LinearMap.smulRight_apply]

lemma tv_symplectic {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) : IsSymplectic (tv w c) := by
  intro x y
  rw [tv_apply, tv_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symp_self w, symp_antisymm x w]
  ring

/-- The symplectic group acts transitively on nonzero vectors. -/
lemma exists_symplectic {μ : Type*} [Fintype μ] [Fact p.Prime] (u v : QV p μ) (hu : u ≠ 0)
    (hv : v ≠ 0) : ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ u = v := by
  -- one transvection when `⟨u, v⟩ ≠ 0`
  have one : ∀ a b : QV p μ, symp a b ≠ 0 →
      ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ a = b := by
    intro a b hab
    refine ⟨tv (b - a) (-(symp a b)⁻¹), tv_symplectic _ _, ?_⟩
    rw [tv_apply]
    have e1 : symp (b - a) a = - symp a b := by
      rw [map_sub, LinearMap.sub_apply, symp_self, sub_zero, symp_antisymm]
    rw [e1]
    have e2 : -(symp a b)⁻¹ * -symp a b = 1 := by
      rw [neg_mul_neg, inv_mul_cancel₀ hab]
    rw [e2, one_smul]
    abel
  by_cases huv : symp u v = 0
  · -- go through an intermediate vector
    obtain ⟨x1, hx1⟩ : ∃ x, symp u x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (symp_left u h)
    obtain ⟨x2, hx2⟩ : ∃ x, symp v x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (symp_left v h)
    obtain ⟨x, hux, hvx⟩ : ∃ x, symp u x ≠ 0 ∧ symp v x ≠ 0 := by
      by_cases h1 : symp v x1 = 0
      · by_cases h2 : symp u x2 = 0
        · refine ⟨x1 + x2, ?_, ?_⟩
          · rw [map_add, h2, add_zero]
            exact hx1
          · rw [map_add, h1, zero_add]
            exact hx2
        · exact ⟨x2, h2, hx2⟩
      · exact ⟨x1, hx1, h1⟩
    obtain ⟨ψ1, hψ1, h1⟩ := one u x hux
    have hxv : symp x v ≠ 0 := by
      rw [symp_antisymm]
      exact neg_ne_zero.mpr hvx
    obtain ⟨ψ2, hψ2, h2⟩ := one x v hxv
    refine ⟨ψ2 ∘ₗ ψ1, symplectic_comp ψ1 ψ2 hψ1 hψ2, ?_⟩
    simp [h1, h2]
  · exact one u v huv

end P32

namespace T45

open Real

lemma qE_eq (q : ℕ) (x : ℝ) :
    qaryEntropy q x = x * log ((q : ℝ) - 1) - x * log x - (1 - x) * log (1 - x) := by
  unfold qaryEntropy binEntropy
  have : (((q : ℤ) - 1 : ℤ) : ℝ) = (q : ℝ) - 1 := by push_cast; ring
  rw [this, log_inv, log_inv]
  ring

lemma qE_tangent (q : ℕ) (δ x : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    qaryEntropy q x ≤ qaryEntropy q δ + (log ((q : ℝ) - 1) - log δ + log (1 - δ)) * (x - δ) := by
  rw [qE_eq, qE_eq]
  have hA : x * (log δ - log x) ≤ δ - x := by
    rcases eq_or_lt_of_le hx0 with hx | hx
    · rw [← hx]
      simp
      linarith
    · have h1 := log_le_sub_one_of_pos (show 0 < δ / x by positivity)
      rw [log_div hδ0.ne' hx.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hx.le
      have e : x * (δ / x - 1) = δ - x := by field_simp
      linarith
  have hB : (1 - x) * (log (1 - δ) - log (1 - x)) ≤ x - δ := by
    have h1x : 0 < 1 - x := by linarith
    have h1d : 0 < 1 - δ := by linarith
    have h1 := log_le_sub_one_of_pos (show 0 < (1 - δ) / (1 - x) by positivity)
    rw [log_div h1d.ne' h1x.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h1x.le
    have e : (1 - x) * ((1 - δ) / (1 - x) - 1) = x - δ := by field_simp; ring
    linarith
  nlinarith [hA, hB]

lemma qE_top (q : ℕ) (hq : 2 ≤ q) : qaryEntropy q (1 - 1 / (q : ℝ)) = log q := by
  rw [qE_eq]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have e1 : 1 - (1 - 1 / (q : ℝ)) = 1 / q := by ring
  have e2 : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q := by field_simp
  rw [e1, e2, log_div (by linarith) hq0.ne', one_div, log_inv]
  field_simp
  ring

lemma Hq_top (q : ℕ) (hq : 2 ≤ q) : BeatingGV42.Hq q (1 - 1 / (q : ℝ)) = 1 := by
  unfold BeatingGV42.Hq
  rw [qE_top q hq]
  have : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  field_simp

lemma Hq_mono (q : ℕ) (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - 1 / (q : ℝ)) :
    BeatingGV42.Hq q a ≤ BeatingGV42.Hq q b := by
  unfold BeatingGV42.Hq
  have hl : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  apply div_le_div_of_nonneg_right _ hl.le
  exact (qaryEntropy_strictMonoOn hq).monotoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

lemma Htilde_mono (q : ℕ) (hq : 2 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Htilde q a ≤ Htilde q b := by
  unfold Htilde
  split_ifs with h1 h2 h2
  · exact Hq_mono q hq ha hab h2
  · calc BeatingGV42.Hq q a ≤ BeatingGV42.Hq q (1 - 1 / (q : ℝ)) := Hq_mono q hq ha h1 le_rfl
      _ = 1 := Hq_top q hq
  · exfalso
    exact h1 (hab.trans h2)
  · exact le_rfl

/-- The key comparison `δ φ(x) ≤ x φ(δ)` for `x ≥ δ ≥ 1 − p^{r−1}`. -/
lemma key (p : ℕ) [Fact p.Prime] (r δ x : ℝ) (hr1 : r < 1) (hr0 : 0 < r) (hδ0 : 0 < δ)
    (hδq : δ ≤ 1 - 1 / ((p ^ 2 : ℕ) : ℝ)) (hδx : δ ≤ x) (hstar : 1 - (p : ℝ) ^ (r - 1) ≤ δ) :
    δ * (r - 1 + 2 * Htilde (p ^ 2) x) ≤ x * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ 2 := by nlinarith
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set Q : ℝ := ((p ^ 2 : ℕ) : ℝ) with hQ
  have hQ1 : (1 : ℝ) < Q := by rw [hQ]; exact_mod_cast (show 1 < p ^ 2 by omega)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : log Q = 2 * log p := by
    rw [hQ]
    push_cast
    rw [log_pow]
    push_cast
    ring
  have hlp : 0 < log (p : ℝ) := log_pos hP1
  have hlQ : 0 < log Q := by rw [hlogQ]; linarith
  have hδ1 : δ < 1 := by
    have : 0 < 1 / Q := by positivity
    linarith
  -- the case `x ≤ 1 − 1/Q`
  have case1 : ∀ y : ℝ, δ ≤ y → y ≤ 1 - 1 / Q →
      δ * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) y) ≤ y * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := by
    intro y hδy hy
    have hy1 : y < 1 := by
      have : 0 < 1 / Q := by positivity
      linarith
    have htan := qE_tangent (p ^ 2) δ y hδ0 hδ1 (by linarith) hy1
    set D := log (((p ^ 2 : ℕ) : ℝ) - 1) - log δ + log (1 - δ) with hD
    have hid : qaryEntropy (p ^ 2) δ - δ * D = - log (1 - δ) := by
      rw [qE_eq, hD]
      ring
    have hlog1 : log (1 - δ) ≤ (r - 1) * log p := by
      have h1 : 0 < 1 - δ := by linarith
      have h2 : 1 - δ ≤ (p : ℝ) ^ (r - 1) := by linarith
      calc log (1 - δ) ≤ log ((p : ℝ) ^ (r - 1)) := log_le_log h1 h2
        _ = (r - 1) * log p := by rw [log_rpow hP0]
    unfold BeatingGV42.Hq
    rw [← hQ]
    have key2 : δ * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) y) ≤
        y * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) δ) := by
      have hmul : δ * qaryEntropy (p ^ 2) y ≤ δ * (qaryEntropy (p ^ 2) δ + D * (y - δ)) :=
        mul_le_mul_of_nonneg_left htan hδ0.le
      have hfac : 0 ≤ (y - δ) * ((r - 1) * log Q - 2 * log (1 - δ)) := by
        apply mul_nonneg (by linarith)
        rw [hlogQ]
        nlinarith
      nlinarith [hmul, hfac, hid]
    have e1 : δ * (r - 1 + 2 * (qaryEntropy (p ^ 2) y / log Q)) =
        δ * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) y) / log Q := by
      field_simp
    have e2 : y * (r - 1 + 2 * (qaryEntropy (p ^ 2) δ / log Q)) =
        y * ((r - 1) * log Q + 2 * qaryEntropy (p ^ 2) δ) / log Q := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right key2 hlQ.le
  unfold Htilde
  rw [← hQ]
  split_ifs with hx
  · exact case1 x hδx hx
  · push_neg at hx
    have h1 := case1 (1 - 1 / Q) (hδq.trans (by rw [hQ])) le_rfl
    rw [hQ, Hq_top (p ^ 2) hq2, ← hQ] at h1
    -- `δ (r + 1) ≤ (1 − 1/Q) K` forces `K > 0`
    have hK : 0 < r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ := by
      by_contra hK
      push_neg at hK
      have hx1 : 0 < 1 - 1 / Q := by
        have : 1 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ1
        linarith
      have : (1 - 1 / Q) * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx1.le hK
      nlinarith
    calc δ * (r - 1 + 2 * 1) = δ * (r - 1 + 2 * 1) := rfl
      _ ≤ (1 - 1 / Q) * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) := h1
      _ ≤ x * (r - 1 + 2 * BeatingGV42.Hq (p ^ 2) δ) :=
          mul_le_mul_of_nonneg_right hx.le hK.le

end T45

namespace T45b

open Real

lemma theta_bounds (p : ℕ) [Fact p.Prime] (ninn m : ℕ) (hninn : 1 ≤ ninn) :
    0 ≤ (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) ∧
    (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) ≤
      (p : ℝ) ^ (1 - ((ninn + m : ℕ) : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hninn1R : (1 : ℝ) ≤ ninn := by exact_mod_cast hninn
  have h4 : (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hP0.le]
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) := by
      calc (2 : ℝ) ≤ p := by exact_mod_cast hp2
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP1.le (by push_cast; linarith)
    have h3 : 0 < (p : ℝ) ^ ((2 * ninn : ℕ) : ℝ) := by positivity
    rw [inv_le_comm₀ h3 (by norm_num)]
    linarith
  have h5 : 0 < 1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ)) := by linarith
  have hpos : 0 < (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) := by positivity
  refine ⟨div_nonneg hpos.le h5.le, ?_⟩
  rw [div_le_iff₀ h5]
  have e : (p : ℝ) ^ (1 - ((ninn + m : ℕ) : ℝ)) = p * (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_one]
  rw [e]
  set a := (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ))
  set b := (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))
  have hP2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  -- a ≤ p a (1 − b) since p (1 − b) ≥ 2 · 1/2 = 1
  have h6 : 1 ≤ (p : ℝ) * (1 - b) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP2) h5.le]
  have h7 := mul_le_mul_of_nonneg_left h6 hpos.le
  linarith

lemma exp_bound (r R η ζ κ Hd Ht Ht' n ninn w d₀ m : ℝ) (hm : m = r * ninn)
    (hP1 : ninn * (w * (r - 1 + 2 * Ht')) ≤ ninn * (n * (r - 1 + 2 * Hd)))
    (hP2 : r * ninn * ((1 - ζ) * (1 - R) / 2 * n) ≤ r * ninn * d₀)
    (hP3 : (η + ζ) * r * (1 - R) * (n * ninn) ≤ κ / 4 * (n * ninn))
    (hP4 : κ * (n * ninn) = (1 - r * R - 2 * Hd) * (n * ninn))
    (hD : 2 * r * ninn ≤ κ / 4 * (n * ninn)) (hE : 2 * n ≤ κ / 4 * (n * ninn)) (hw : w ≤ n) :
    η * (r * ninn * n * (1 - R)) + n + (2 * m) * (w - d₀ + 1) + w * (1 - (ninn + m)) +
      2 * (w * ninn) * Ht' ≤ -(κ / 4) * (n * ninn) := by
  subst hm
  linarith [hP1, hP2, hP3, hP4, hD, hE, hw]

end T45b

set_option maxHeartbeats 2000000 in
/-- Theorem 4.5 (arXiv:2610.02648v1, p. 18): fix a prime `p` and rates `R, r ∈ (0,1)` with
`R < 1 − 2H_{p²}(1 − p^{r−1})`. For every `ε > 0` there are `η ∈ (0,1]`, `ζ > 0` and `n₀` such that, for every
`n_inn ≥ n₀` with `m = r n_inn ∈ ℕ`, every large `n` and every `[[n, Rn, d]]_{p^m}` outer code that is
`η`-degenerate below some `d₀ ≥ (1 − ζ)(1 − R)n/2`, the Random-Model-2 concatenation has rate `rR`
and, with probability at least `1 − exp(−c n)`, relative distance at least `δ_GV(p, rR) − ε`. -/
theorem solution {p : ℕ} [Fact p.Prime] (R r : ℝ) (hR0 : 0 < R) (hR1 : R < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hRr : R < 1 - 2 * Hq (p ^ 2) (1 - (p : ℝ) ^ (r - 1)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ζ ∧ ∃ n₀ : ℕ, ∃ c > 0, ∃ n₁ : ℕ,
      ∀ ninn ≥ n₀, ∀ m : ℕ, (m : ℝ) = r * ninn → ∀ n ≥ n₁, ∀ k : ℕ, (k : ℝ) = R * n →
      ∀ Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)), IsStabCode Lout k →
      ∀ d₀ : ℕ, (1 - ζ) * (1 - R) / 2 * n ≤ d₀ → IsDegenerateBelow Lout d₀ η →
        (∀ Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn), IsIsotropic (model2Code Lout Ψ) ∧
          Module.finrank (ZMod p) (model2Code Lout Ψ) + m * k = n * ninn) ∧
        1 - Real.exp (-c * n) ≤ unifProb (model2Space p (Fin n) (Fin m) (Fin ninn))
          (fun Ψ => DistAtLeast wt (model2Code Lout Ψ) ((deltaGV p (r * R) - ε) * (n * ninn))) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ 2 := by nlinarith
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hP1
  set Q : ℝ := ((p ^ 2 : ℕ) : ℝ) with hQ
  have hQeq : Q = (p : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have hQ1 : (1 : ℝ) < Q := by rw [hQeq]; nlinarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlQ : 0 < Real.log Q := Real.log_pos hQ1
  set xs : ℝ := 1 - (p : ℝ) ^ (r - 1) with hxs
  have hxs0 : 0 < xs := by
    have : (p : ℝ) ^ (r - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hP1 (by linarith)
    rw [hxs]
    linarith
  have hxsq : xs < 1 - 1 / Q := by
    have h1 : (p : ℝ) ^ (-2 : ℝ) < (p : ℝ) ^ (r - 1) :=
      Real.rpow_lt_rpow_of_exponent_lt hP1 (by linarith)
    have h2 : (p : ℝ) ^ (-2 : ℝ) = 1 / Q := by
      rw [hQeq, Real.rpow_neg hP0.le, one_div]
      norm_cast
    rw [hxs]
    linarith
  set y : ℝ := (1 - r * R) / 2 with hy
  have hrR : r * R < R := by nlinarith
  have hHxs : BeatingGV42.Hq (p ^ 2) xs < y := by
    have hh : Hq (p ^ 2) (1 - (p : ℝ) ^ (r - 1)) = BeatingGV42.Hq (p ^ 2) xs := rfl
    rw [hh] at hRr
    rw [hy]
    linarith
  -- strict monotonicity of `H_q` on `[0, 1 − 1/q]`
  have hHq_strict : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 - 1 / Q →
      BeatingGV42.Hq (p ^ 2) a < BeatingGV42.Hq (p ^ 2) b := by
    intro a b ha hab hb
    unfold BeatingGV42.Hq
    rw [← hQ]
    apply div_lt_div_of_pos_right _ hlQ
    exact Real.qaryEntropy_strictMonoOn hq2 ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  set g := deltaGV p (r * R) with hg
  have hset_ne : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x ≤ 1 - 1 / ((p ^ 2 : ℕ) : ℝ) ∧
      BeatingGV42.Hq (p ^ 2) x ≤ (1 - r * R) / 2} := by
    refine ⟨le_rfl, ?_, ?_⟩
    · have : 1 / Q < 1 := by rw [div_lt_one hQ0]; exact hQ1
      rw [← hQ]
      linarith
    · simp only [BeatingGV42.Hq, Real.qaryEntropy_zero, zero_div]
      have : 0 < 1 - r * R := by nlinarith
      linarith
  have hgq : g ≤ 1 - 1 / Q := by
    rw [hg]
    unfold deltaGV RLCDiscrepancy.Supplement.hqInv
    apply csSup_le ⟨0, hset_ne⟩
    rintro x ⟨_, hx, _⟩
    rw [hQ]
    exact hx
  set δ := max xs (g - ε) with hδ
  have hδxs : xs ≤ δ := le_max_left _ _
  have hδg : g - ε ≤ δ := le_max_right _ _
  have hδ0 : 0 < δ := lt_of_lt_of_le hxs0 hδxs
  have hδq : δ ≤ 1 - 1 / Q := max_le hxsq.le (by linarith)
  have hHδ : BeatingGV42.Hq (p ^ 2) δ < y := by
    rcases le_total (g - ε) xs with hle | hle
    · rw [hδ, max_eq_left hle]
      exact hHxs
    · rw [hδ, max_eq_right hle]
      by_contra hcon
      push_neg at hcon
      have hgle : g ≤ g - ε := by
        rw [hg]
        unfold deltaGV RLCDiscrepancy.Supplement.hqInv
        apply csSup_le ⟨0, hset_ne⟩
        rintro x ⟨hx0, hxq, hxy⟩
        by_contra hlt
        push_neg at hlt
        have h1 := hHq_strict (g - ε) x (by linarith) hlt (by rw [hQ]; exact hxq)
        rw [hy] at hcon
        linarith
      linarith
  set Hd := BeatingGV42.Hq (p ^ 2) δ with hHd
  set κ := 1 - r * R - 2 * Hd with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]
    rw [hy] at hHδ
    linarith
  have h1R : 0 < 1 - R := by linarith
  have hden : 0 < 8 * r * (1 - R) := by positivity
  set ζ := κ / (8 * r * (1 - R)) with hζ
  set η := min 1 ζ with hη
  have hζ0 : 0 < ζ := div_pos hκ0 hden
  have hη0 : 0 < η := lt_min one_pos hζ0
  have hηζ : η ≤ ζ := min_le_right _ _
  have hηζr : (η + ζ) * r * (1 - R) ≤ κ / 4 := by
    have h1 : ζ * (8 * r * (1 - R)) = κ := by rw [hζ]; field_simp
    have h2 : (η + ζ) * (r * (1 - R)) ≤ (2 * ζ) * (r * (1 - R)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨η, ζ, hη0, min_le_left _ _, hζ0, ⌈8 / κ⌉₊ + ⌈8 / (κ * Real.log p)⌉₊ + 1, 1, one_pos,
    ⌈8 * r / κ⌉₊ + 1, ?_⟩
  intro ninn hninn m hm n hn k hk Lout hL d₀ hd₀ hdeg
  have hninn1 : 1 ≤ ninn := by omega
  have hn1 : 1 ≤ n := by omega
  have hninnR : (8 / κ) ≤ (ninn : ℝ) := by
    have := Nat.le_ceil (8 / κ)
    have h2 : ((⌈8 / κ⌉₊ : ℕ) : ℝ) ≤ ninn := by exact_mod_cast (by omega : ⌈8 / κ⌉₊ ≤ ninn)
    linarith
  have hninnR2 : 8 / (κ * Real.log p) ≤ (ninn : ℝ) := by
    have := Nat.le_ceil (8 / (κ * Real.log p))
    have h2 : ((⌈8 / (κ * Real.log p)⌉₊ : ℕ) : ℝ) ≤ ninn := by
      exact_mod_cast (by omega : ⌈8 / (κ * Real.log p)⌉₊ ≤ ninn)
    linarith
  have hnR : 8 * r / κ ≤ (n : ℝ) := by
    have := Nat.le_ceil (8 * r / κ)
    have h2 : ((⌈8 * r / κ⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈8 * r / κ⌉₊ ≤ n)
    linarith
  have hninnpos : (0 : ℝ) < ninn := by exact_mod_cast hninn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmle : m ≤ ninn := by
    have : (m : ℝ) ≤ ninn := by rw [hm]; nlinarith
    exact_mod_cast this
  refine ⟨fun Ψ hΨ => ?_, ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := proposition_2_5 Lout hL (fun i => (Ψ i).1) (fun i => (Ψ i).2) hΨ
    exact ⟨h1, h3⟩
  · -- the threshold and the union bound of Proposition 4.4
    set t : ℝ := (g - ε) * (n * ninn) with ht
    set h : ℕ := ⌊t⌋₊ with hhdef
    have hhN : (h : ℝ) ≤ δ * (n * ninn) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · calc (h : ℝ) ≤ t := Nat.floor_le ht0
          _ ≤ δ * (n * ninn) := by rw [ht]; exact mul_le_mul_of_nonneg_right hδg (by positivity)
      · have : h = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [this, Nat.cast_zero]
        positivity
    have hP44 := (proposition_4_4 hmle Lout hL.1 h).2 d₀ η hdeg
    obtain ⟨hd1, hdd, -, -, -⟩ := hdeg
    -- size of `L_out`
    have hfr : Module.finrank (ZMod p) Lout + m * k = m * n := by
      have := hL.2
      simpa [Fintype.card_fin] using this
    have hcardL : (Nat.card Lout : ℝ) = (p : ℝ) ^ ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
        ZMod.card]
      push_cast
      ring
    have hfrR : ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) = r * ninn * n * (1 - R) := by
      have : ((Module.finrank (ZMod p) Lout : ℕ) : ℝ) + (m : ℝ) * k = (m : ℝ) * n := by
        exact_mod_cast hfr
      rw [hm, hk] at this
      linarith
    set θ : ℝ := (p : ℝ) ^ (-((ninn + m : ℕ) : ℝ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℝ))) with hθ
    obtain ⟨hθ0, hθle⟩ := T45b.theta_bounds p ninn m hninn1
    rw [← hθ] at hθ0 hθle
    -- each term of the sum
    set N : ℝ := (n : ℝ) * ninn with hN
    have hNpos : 0 < N := by positivity
    have hterm : ∀ w ∈ Finset.Icc d₀ n, (Nat.card Lout : ℝ) ^ η *
        ((n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * θ ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ))))
        ≤ (p : ℝ) ^ (-(κ / 4) * N) := by
      intro w hw
      obtain ⟨hdw, hwn⟩ := Finset.mem_Icc.mp hw
      have hw1 : 1 ≤ w := le_trans hd1 hdw
      have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
      have hwnR : (w : ℝ) ≤ n := by exact_mod_cast hwn
      set Ht' := Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ)) with hHt'
      set x := δ * n / w with hx
      set Ht := Htilde (p ^ 2) x with hHt
      have hxδ : δ ≤ x := by
        rw [hx, le_div_iff₀ hwpos]
        exact mul_le_mul_of_nonneg_left hwnR hδ0.le
      have hHtle : Ht' ≤ Ht := by
        apply T45.Htilde_mono (p ^ 2) hq2 (by positivity)
        rw [hx]
        push_cast
        rw [div_le_div_iff₀ (by positivity) hwpos]
        nlinarith
      have hkey := T45.key p r δ x hr1 hr0 hδ0 (by rw [← hQ]; exact hδq) hxδ (by rw [← hxs]; exact hδxs)
      -- `w (r − 1 + 2 H̃(x)) ≤ n (r − 1 + 2 H(δ))`
      have hkey2 : (w : ℝ) * (r - 1 + 2 * Ht) ≤ n * (r - 1 + 2 * Hd) := by
        have e : x * w = δ * n := by rw [hx]; field_simp
        have := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ w / δ by positivity)
        have e2 : w / δ * (δ * (r - 1 + 2 * Ht)) = w * (r - 1 + 2 * Ht) := by field_simp
        have e3 : w / δ * (x * (r - 1 + 2 * Hd)) = n * (r - 1 + 2 * Hd) := by
          rw [show w / δ * (x * (r - 1 + 2 * Hd)) = (x * w) / δ * (r - 1 + 2 * Hd) by ring, e]
          field_simp
        rw [e2, e3] at this
        exact this
      -- the factors as powers of `p`
      have hF1 : (Nat.card Lout : ℝ) ^ η = (p : ℝ) ^ (η * (r * ninn * n * (1 - R))) := by
        rw [hcardL, ← Real.rpow_mul hP0.le, hfrR, mul_comm]
      have hF2 : (n.choose w : ℝ) ≤ (p : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        have h1 : n.choose w ≤ 2 ^ n := Nat.choose_le_two_pow n w
        have h2 : (2 : ℝ) ^ n ≤ (p : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) n
        calc (n.choose w : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h1
          _ ≤ _ := h2
      have hF3 : ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) =
          (p : ℝ) ^ ((2 * m : ℝ) * ((w : ℝ) - d₀ + 1)) := by
        rw [← pow_mul, ← Real.rpow_natCast]
        congr 1
        push_cast [Nat.cast_sub hdw]
        ring
      have hF4 : θ ^ w ≤ (p : ℝ) ^ ((w : ℝ) * (1 - ((ninn + m : ℕ) : ℝ))) := by
        rw [Real.rpow_mul hP0.le] at *
        calc θ ^ w ≤ ((p : ℝ) ^ (1 - ((ninn + m : ℕ) : ℝ))) ^ w := pow_le_pow_left₀ hθ0 hθle w
          _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le]
              ring_nf
      have hF5 : ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Ht') =
          (p : ℝ) ^ (2 * ((w : ℝ) * ninn) * Ht') := by
        rw [show ((p : ℝ) ^ 2) = (p : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hP0.le]
        push_cast
        ring_nf
      rw [hF1, hF3, hF5]
      have hC0 : (0 : ℝ) ≤ n.choose w := Nat.cast_nonneg _
      have hθw0 : 0 ≤ θ ^ w := pow_nonneg hθ0 w
      calc (p : ℝ) ^ (η * (r * ninn * n * (1 - R))) * ((n.choose w : ℝ) *
            (p : ℝ) ^ ((2 * m : ℝ) * ((w : ℝ) - d₀ + 1)) * θ ^ w *
            (p : ℝ) ^ (2 * ((w : ℝ) * ninn) * Ht'))
          ≤ (p : ℝ) ^ (η * (r * ninn * n * (1 - R))) * ((p : ℝ) ^ (n : ℝ) *
            (p : ℝ) ^ ((2 * m : ℝ) * ((w : ℝ) - d₀ + 1)) *
            (p : ℝ) ^ ((w : ℝ) * (1 - ((ninn + m : ℕ) : ℝ))) *
            (p : ℝ) ^ (2 * ((w : ℝ) * ninn) * Ht')) := by
            gcongr
        _ = (p : ℝ) ^ (η * (r * ninn * n * (1 - R)) + n + (2 * m : ℝ) * ((w : ℝ) - d₀ + 1) +
              (w : ℝ) * (1 - ((ninn + m : ℕ) : ℝ)) + 2 * ((w : ℝ) * ninn) * Ht') := by
            rw [Real.rpow_add hP0, Real.rpow_add hP0, Real.rpow_add hP0, Real.rpow_add hP0]
            ring
        _ ≤ (p : ℝ) ^ (-(κ / 4) * N) := by
            apply Real.rpow_le_rpow_of_exponent_le hP1.le
            -- the exponent estimate
            have hmR : (m : ℝ) = r * ninn := hm
            have hd0R : (1 - ζ) * (1 - R) / 2 * n ≤ (d₀ : ℝ) := hd₀
            have hP1 : (ninn : ℝ) * ((w : ℝ) * (r - 1 + 2 * Ht')) ≤ (ninn : ℝ) * (n * (r - 1 + 2 * Hd)) := by
              apply mul_le_mul_of_nonneg_left _ hninnpos.le
              have h1 : (w : ℝ) * (r - 1 + 2 * Ht') ≤ (w : ℝ) * (r - 1 + 2 * Ht) :=
                mul_le_mul_of_nonneg_left (by linarith) hwpos.le
              linarith
            have hP2 : r * ninn * ((1 - ζ) * (1 - R) / 2 * n) ≤ r * ninn * d₀ :=
              mul_le_mul_of_nonneg_left hd0R (by positivity)
            have hP3 : (η + ζ) * r * (1 - R) * (n * ninn) ≤ κ / 4 * (n * ninn) :=
              mul_le_mul_of_nonneg_right hηζr (by positivity)
            have hP4 : κ * (n * ninn) = (1 - r * R - 2 * Hd) * (n * ninn) := by rw [hκ]
            have hD : 2 * r * ninn ≤ κ / 4 * (n * ninn) := by
              have h8 : 8 * r ≤ κ * n := by
                rw [div_le_iff₀ hκ0] at hnR
                linarith
              have := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ ninn / 4 by positivity)
              linarith
            have hE : 2 * (n : ℝ) ≤ κ / 4 * (n * ninn) := by
              have h8 : 8 ≤ κ * ninn := by
                rw [div_le_iff₀ hκ0] at hninnR
                linarith
              have := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ n / 4 by positivity)
              linarith
            have hfin := T45b.exp_bound r R η ζ κ Hd Ht Ht' n ninn w d₀ m hmR hP1 hP2 hP3 hP4 hD hE hwnR
            rw [hN]
            push_cast
            linarith [hfin]
    -- summing
    have hsum : (Nat.card Lout : ℝ) ^ η * ∑ w ∈ Finset.Icc d₀ n,
        (n.choose w : ℝ) * ((p : ℝ) ^ (2 * m)) ^ (w - d₀ + 1) * θ ^ w *
          ((p : ℝ) ^ 2) ^ (((w * ninn : ℕ) : ℝ) * Htilde (p ^ 2) ((h : ℝ) / ((w * ninn : ℕ) : ℝ)))
        ≤ Real.exp (-1 * n) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _w ∈ Finset.Icc d₀ n, (p : ℝ) ^ (-(κ / 4) * N) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc d₀ n).card : ℝ) * (p : ℝ) ^ (-(κ / 4) * N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * Real.exp (-2 * n) := by
            apply mul_le_mul _ _ (by positivity) (by positivity)
            · have : (Finset.Icc d₀ n).card ≤ n + 1 := by
                rw [Nat.card_Icc]
                omega
              exact_mod_cast this
            · rw [Real.rpow_def_of_pos hP0]
              apply Real.exp_le_exp.mpr
              rw [hN]
              have h8 : 8 ≤ κ * Real.log p * ninn := by
                rw [div_le_iff₀ (by positivity)] at hninnR2
                linarith
              have := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ n / 4 by positivity)
              linarith
        _ ≤ Real.exp n * Real.exp (-2 * n) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Real.add_one_le_exp (n : ℝ)
            linarith
        _ = Real.exp (-1 * n) := by
            rw [← Real.exp_add]
            congr 1
            ring
    -- complement
    haveI hfinS : Finite (Submodule (ZMod p) (QV p (Fin ninn))) :=
      Finite.of_injective (fun L : Submodule (ZMod p) (QV p (Fin ninn)) => (L : Set (QV p (Fin ninn))))
        SetLike.coe_injective
    haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)) := Module.finite_of_finite (ZMod p)
    have hex : ∃ x : Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)),
        IsInnerEncoding x.1 x.2 := by
      let ι : (Fin (ninn - m) → ZMod p) →ₗ[ZMod p] QV p (Fin ninn) :=
        { toFun := fun a i => if h : m ≤ i.val then (a ⟨i.val - m, by omega⟩, 0) else 0
          map_add' := by
            intro a b
            funext i
            by_cases h : m ≤ i.val <;> simp [h]
          map_smul' := by
            intro c a
            funext i
            by_cases h : m ≤ i.val <;> simp [h] }
      let φ : QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn) :=
        { toFun := fun u i => if h : i.val < m then u ⟨i.val, h⟩ else 0
          map_add' := by
            intro a b
            funext i
            by_cases h : i.val < m <;> simp [h]
          map_smul' := by
            intro c a
            funext i
            by_cases h : i.val < m <;> simp [h] }
      have hι : ∀ a i, ι a i = if h : m ≤ i.val then (a ⟨i.val - m, by omega⟩, 0) else 0 :=
        fun _ _ => rfl
      have hφ : ∀ u i, φ u i = if h : i.val < m then u ⟨i.val, h⟩ else 0 := fun _ _ => rfl
      have hιinj : Function.Injective ι := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha
        rw [LinearMap.mem_ker] at ha
        funext j
        have := congrFun ha ⟨j.val + m, by omega⟩
        rw [hι] at this
        simp only [show m ≤ j.val + m by omega, dif_pos] at this
        have e : (⟨j.val + m - m, by omega⟩ : Fin (ninn - m)) = j := Fin.ext (by simp)
        rw [e] at this
        exact (Prod.mk.inj this).1
      refine ⟨(LinearMap.range ι, φ), ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        rw [P32.mem_sympPerp]
        rintro _ ⟨b, rfl⟩
        rw [P32.symp_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [hι, hι]
        split_ifs <;> simp
      · show Module.finrank (ZMod p) (LinearMap.range ι) + Fintype.card (Fin m) = Fintype.card (Fin ninn)
        rw [LinearMap.finrank_range_of_inj hιinj, Module.finrank_fin_fun, Fintype.card_fin,
          Fintype.card_fin]
        omega
      · intro u v
        rw [P32.symp_apply, P32.symp_apply]
        symm
        apply Fintype.sum_of_injective (Fin.castLE hmle) (Fin.castLE_injective hmle)
        · intro i hi
          have hnot : ¬ i.val < m := fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩
          rw [hφ, hφ]
          simp [hnot]
        · intro j
          rw [hφ, hφ]
          simp [Fin.castLE, j.isLt]
      · intro u
        rw [P32.mem_sympPerp]
        rintro _ ⟨a, rfl⟩
        rw [P32.symp_apply]
        apply Finset.sum_eq_zero
        intro i _
        rw [hι, hφ]
        by_cases h1 : m ≤ i.val
        · have h2 : ¬ i.val < m := by omega
          simp [h1, h2]
        · simp [h1]
      · rintro u ⟨a, ha⟩
        funext j
        have := congrFun ha (Fin.castLE hmle j)
        rw [hι, hφ] at this
        have h1 : ¬ m ≤ (Fin.castLE hmle j).val := by simp [Fin.castLE]
        have h2 : (Fin.castLE hmle j).val < m := by simp [Fin.castLE]
        rw [dif_neg h1, dif_pos h2] at this
        have e : (⟨(Fin.castLE hmle j).val, h2⟩ : Fin m) = j := Fin.ext (by simp [Fin.castLE])
        rw [e] at this
        rw [← this]
        rfl
    obtain ⟨x0, hx0⟩ := hex
    have hSne : (model2Space p (Fin n) (Fin m) (Fin ninn)).Nonempty :=
      ⟨fun _ => x0, fun _ => hx0⟩
    have hSpos : (0 : ℝ) < (model2Space p (Fin n) (Fin m) (Fin ninn)).ncard := by
      exact_mod_cast Set.ncard_pos (Set.toFinite _) |>.mpr hSne
    have hcover : model2Space p (Fin n) (Fin m) (Fin ninn) ⊆
        {Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
          DistAtLeast wt (model2Code Lout Ψ) ((deltaGV p (r * R) - ε) * (n * ninn))} ∪
        {Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
          codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)} := by
      intro Ψ hΨ
      by_cases hD : DistAtLeast wt (model2Code Lout Ψ) ((deltaGV p (r * R) - ε) * (n * ninn))
      · exact Or.inl ⟨hΨ, hD⟩
      · right
        refine ⟨hΨ, ?_⟩
        unfold DistAtLeast at hD
        push_neg at hD
        obtain ⟨v, hv1, hv2, hvt⟩ := hD
        have hvh : wt v ≤ h := by
          rw [hhdef]
          apply Nat.le_floor
          rw [ht, hg]
          exact hvt.le
        unfold codeDist
        exact (iInf₂_le v ⟨hv1, hv2⟩).trans (by exact_mod_cast hvh)
    have hncard := (Set.ncard_le_ncard hcover (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    unfold unifProb at hP44 ⊢
    have hP44' : (({Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
        codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)}.ncard : ℕ) : ℝ) /
        (model2Space p (Fin n) (Fin m) (Fin ninn)).ncard ≤ Real.exp (-1 * n) := hP44.trans hsum
    rw [div_le_iff₀ hSpos] at hP44'
    rw [le_div_iff₀ hSpos]
    have hc : ((model2Space p (Fin n) (Fin m) (Fin ninn)).ncard : ℝ) ≤
        ({Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
          DistAtLeast wt (model2Code Lout Ψ) ((deltaGV p (r * R) - ε) * (n * ninn))}.ncard : ℝ) +
        ({Ψ | Ψ ∈ model2Space p (Fin n) (Fin m) (Fin ninn) ∧
          codeDist wt (model2Code Lout Ψ) ≤ (h : ℕ∞)}.ncard : ℝ) := by exact_mod_cast hncard
    linarith
