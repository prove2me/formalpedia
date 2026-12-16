-- Prove2me | solution 1 for MayersQKD.string_qot_security
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:22:09.19338+00:00
-- url     : https://prove2.me/submissions/572a4a64-62c6-45d7-9883-093ce0cc10cc

import Theorems.hex_35.hex_41.Thm_MayersQKD_accepted_information_continuity
import Theorems.hex_94.hex_76.Thm_MayersQKD_accepted_truncation
import Theorems.hex_39.hex_3e.Thm_MayersQKD_random_f_distance
import Mathlib
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect
import Theorems.hex_09.hex_3d.Thm_MayersQKD_sampling_bound

open MayersQKD MayersBC Classical
open scoped ComplexConjugate
variable {n r m : ℕ}
private lemma orthoBit (t : Bool) (a b : ZMod 2) :
    ∑ x, bb84Amp t b x * conj (bb84Amp t a x) = if a = b then (1:ℂ) else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  have z : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have o : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [z,o]
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have bit (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> cases t <;>
    simp [bb84Amp] <;> field_simp <;> ring_nf <;> norm_num [sq, show (1 : ZMod 2).val = 1 by rfl]

variable {N : ℕ}

private lemma orthoState (θ : Bases N) (a b : Bits N) :
    inner ℂ (bb84State θ a) (bb84State θ b) = if a = b then (1:ℂ) else 0 := by
  rw [PiLp.inner_apply]
  change ∑ x : Bits N, (∏ i, bb84Amp (θ i) (b i) (x i)) *
    conj (∏ i, bb84Amp (θ i) (a i) (x i)) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => bb84Amp (θ i) (b i) x * conj (bb84Amp (θ i) (a i) x))]
  simp_rw [orthoBit]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

private lemma diagonal (φ : Bases n) (a w : Bits n) (E : Finset (Fin n)) (τ : ℝ) (j : Bool) :
    proj j φ w E τ (bb84State φ a) =
      if ((posDist E a w : ℝ) ≤ τ ↔ j = true) then bb84State φ a else 0 := by
  let K := Lsub j φ w E τ
  change K.starProjection _ = _
  have iff : ((posDist E a w : ℝ) ≤ τ ↔ j = true) ↔
      (if j then (posDist E a w : ℝ) ≤ τ else τ < (posDist E a w : ℝ)) := by
    cases j <;> simp
  split
  · next h =>
      have hm : bb84State φ a ∈ K := Submodule.subset_span ⟨a,rfl,iff.mp h⟩
      exact Submodule.starProjection_eq_self_iff.mpr hm
  next h =>
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.zero_mem)
    intro x hx
    rw [sub_zero]
    unfold K Lsub at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,rfl,hb⟩ := hx
      rw [orthoState,if_neg (show a ≠ b from fun he => h (iff.mpr (he.symm ▸ hb)))]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul c x _ hx => rw [inner_smul_right,hx,mul_zero]

private noncomputable def projected (A : Attack n r m) (δ ε : ℝ) (s : A.Seed) (c : Bool)
    (θ : Bases n) (R : Finset (Fin n)) (w : Bits n) : ℝ :=
  (1/8:ℝ)^n * ∑ a : Bits n, ‖A.M s w (proj true (A.commit s) w
    (T0 θ (A.commit s) ∩ R) (δ*n) (P0 A ε s w R θ c (bb84State (A.commit s) a)))‖^2

private lemma totalBound (δ ε γ : ℝ) (hδ : 0 ≤ δ) (hδε : δ < ε) (hγ : 0 < γ)
    (h6 : 6*γ ≤ (ε-δ)^2) (A : Attack n r m) (s : A.Seed) (c : Bool) :
    (∑ θ, ∑ R, ∑ w, projected A δ ε s c θ R w) ≤ (2:ℝ)^(-(4*γ*n)) := by
  refine le_trans ?_ (sampling_bound δ ε γ hδ hδε hγ h6 A s c)
  unfold mass
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply le_of_eq
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [projected, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [P0,diagonal,alphaWeight,J, Bool.false_eq_true, iff_false]
  by_cases h : (posDist (EcOf A s w R θ c) a w : ℝ) ≤ ε * n
  · simp [h]
  by_cases ht : (posDist (T0 θ (A.commit s) ∩ R) a w : ℝ) ≤ δ*n <;> simp [h,ht,diagonal]

private lemma marginalBound {B V : Type} [Fintype B] [Fintype V]
    (μ : WildeQIT.FinDist B) (p : B → V → ℝ) (q : V → ℝ) :
    (∑ b, ∑ v, |p b v - μ.prob b * ∑ i, p i v|) ≤
      2 * ∑ b, ∑ v, |p b v - μ.prob b * q v| := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b v => |p b v - μ.prob b * q v|),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h : |q v - ∑ i, p i v| ≤ ∑ i, |p i v - μ.prob i * q v| := by
    rw [abs_sub_comm]
    simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul] using
      (Finset.abs_sum_le_sum_abs (fun i => p i v - μ.prob i * q v) Finset.univ)
  calc
    _ ≤ ∑ b, (|p b v - μ.prob b * q v| + μ.prob b * |q v - ∑ i, p i v|) := by
      refine Finset.sum_le_sum fun b _ => ?_
      simpa only [← mul_sub, abs_mul, abs_of_nonneg (μ.nonneg b)] using
        abs_sub_le (p b v) (μ.prob b * q v) (μ.prob b * ∑ i, p i v)
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul]; linarith

private lemma absorb (x : ℝ) (hx : 0 < x) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → 1 ≤ (n:ℝ) →
      24 * ((n:ℝ)+1) ≤ (2:ℝ)^(x*n) := by
  let a := Real.log 2 * x
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) hx
  obtain ⟨k,hk⟩ := exists_nat_gt (192 / a^2)
  refine ⟨k, fun n hn hn1 => ?_⟩
  have h : 192 < (n:ℝ) * a^2 := (div_lt_iff₀ (by positivity : 0 < a^2)).mp
    (hk.trans_le (by exact_mod_cast hn))
  rw [Real.rpow_def_of_pos (by norm_num), ← mul_assoc]
  change _ ≤ Real.exp (a*n)
  rw [show a*n = a*n/2 + a*n/2 by ring, Real.exp_add]
  have he := Real.add_one_le_exp (a*n/2)
  refine le_trans ?_ (mul_self_le_mul_self (by positivity) he)
  nlinarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)]

private lemma finishBound (κ t M n : ℝ) (hM : 0 ≤ M) (hm : M ≤ n)
    (h : t ≤ 8 * (2:ℝ)^(-(κ*n)))
    (ha : 24 * (n+1) ≤ (2:ℝ)^((κ/4)*n)) :
    8 * (M+1) * Real.sqrt t ≤ (2:ℝ)^(-((κ/4)*n)) := by
  have hs : Real.sqrt t ≤ 3 * (2:ℝ)^(-((κ/2)*n)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
    rw [mul_pow, sq ((2:ℝ)^(-((κ/2)*n))), ← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show -(κ/2*n) + -(κ/2*n) = -(κ*n) by ring]
    gcongr
    norm_num
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8 * (M+1))).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show 8 * (M+1) * 3 ≤ (2:ℝ)^((κ/4)*n) by linarith)
    (by positivity : 0 ≤ (2:ℝ)^(-((κ/2)*n)))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by ring))

theorem solution (δ d ρ : ℝ) (hδ : 0 ≤ δ) (hδd : δ < 0.12 * d) (hd0 : 0 < d)
    (hd1 : d ≤ 1 / 2) (hρ : WildeQIT.binaryEntropy d + ρ < 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ r m : ℕ,
      ((r : ℝ) + m ≤ ρ * blockLen n) →
      ∀ (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m)),
        secrecyInfo A δ prior * passProb A δ prior ≤ (2 : ℝ) ^ (-(ξ * n)) := by
  let ε := (δ + 0.12*d)/2
  have he : δ < ε := by unfold ε; linarith
  have hgap : 0 < 0.24*d - 2*ε := by unfold ε; linarith
  let γ := (ε-δ)^2/6
  have hγ : 0 < γ := by unfold γ; have := sub_pos.mpr he; positivity
  have h6 : 6*γ ≤ (ε-δ)^2 := by unfold γ; linarith
  let g := 1 - WildeQIT.binaryEntropy d - ρ
  have hg : 0 < g := by unfold g; linarith
  let κ := min (g*0.12) (2*γ)
  have hk : 0 < κ := by unfold κ; positivity
  have hH : 0 ≤ WildeQIT.binaryEntropy d := by
    have L (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x * Real.logb 2 x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx (div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos hx hx') (Real.log_pos (by norm_num)).le)
    unfold WildeQIT.binaryEntropy
    linarith [L d hd0.le (by linarith), L (1-d) (by linarith) (by linarith)]
  obtain ⟨u,hu⟩ := exists_nat_gt (d / (0.24*d - 2*ε))
  obtain ⟨k,hk'⟩ := absorb (κ/4) (by positivity)
  refine ⟨κ/4, by positivity, max 10 (max u k), ?_⟩
  intro n hn r m hr A prior
  obtain ⟨hn10,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnu,hnk⟩ := max_le_iff.mp hn'
  have hnR : (10:ℝ) ≤ n := by exact_mod_cast hn10
  have hf : 0.24 * (n:ℝ) < blockLen n + (1:ℝ) := Nat.lt_floor_add_one _
  have hf' : (blockLen n:ℝ) ≤ 0.24*n := Nat.floor_le (by positivity)
  have hl : 0.12 * (n:ℝ) ≤ blockLen n := by linarith
  have hd : 2 * (ε * n) ≤ d * blockLen n := by
    have H := (div_lt_iff₀ hgap).mp (hu.trans_le (show (u:ℝ) ≤ n by exact_mod_cast hnu))
    nlinarith [mul_lt_mul_of_pos_left hf hd0]
  have hm : (m:ℝ) ≤ n := by
    have hrho : ρ ≤ 1 := by linarith
    linarith [mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg (α := ℝ) (blockLen n)),
      Nat.cast_nonneg (α := ℝ) r]
  have hc : (r:ℝ)+m+(WildeQIT.binaryEntropy d-1)*blockLen n ≤ -(κ*n) := by
    have h₁ := mul_le_mul_of_nonneg_left hl hg.le
    have h₂ := mul_le_mul_of_nonneg_right (show κ ≤ g*0.12 from min_le_left _ _)
      (Nat.cast_nonneg (α := ℝ) n)
    unfold g at h₁ h₂
    linarith
  have ht : -(2*γ*n) ≤ -(κ*n) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  obtain ⟨q,hq⟩ := accepted_truncation n r m δ ε γ d A prior hγ hd
    (fun s => totalBound δ ε γ hδ he hγ h6 A s true)
  have hbad := (random_f_distance (blockLen n) r m d hd0 hd1).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc)
  have hq' := hq.trans (add_le_add hbad (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht) (by norm_num)))
  refine (accepted_information_continuity n r m δ A prior).trans
    (finishBound κ _ _ _ (Nat.cast_nonneg _) hm ?_ (hk' n hnk (by linarith)))
  refine (marginalBound prior _ q).trans ?_
  refine (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)
