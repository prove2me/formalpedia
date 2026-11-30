-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_dudley_chaining_linf_covers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:58:36.390054+00:00
-- url     : https://prove2.me/submissions/b402494e-6b36-4956-b56f-86f484408253

import Mathlib

open Finset

namespace DUDAux

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma massart {n : ℕ} (P : Finset (Fin n → ℝ)) (hP : P.Nonempty) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ v ∈ P, ∑ i, v i ^ 2 ≤ r ^ 2) :
    (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, P.sup' hP (fun v => ∑ i, sgn (σ i) * v i) ≤
      r * Real.sqrt (2 * Real.log P.card) := by
  set Zσ : (Fin n → Bool) → ℝ := fun σ => P.sup' hP (fun v => ∑ i, sgn (σ i) * v i) with hZσ
  set E : ℝ := (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, Zσ σ with hE
  have hcard2 : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have hmgf : ∀ v ∈ P, ∀ t : ℝ, (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
      Real.exp (t * ∑ i, sgn (σ i) * v i) ≤ Real.exp (t ^ 2 * r ^ 2 / 2) := by
    intro v hv t
    have hprod : ∀ σ : Fin n → Bool, Real.exp (t * ∑ i, sgn (σ i) * v i) =
        ∏ i, Real.exp (t * (sgn (σ i) * v i)) := by
      intro σ; rw [mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i b => Real.exp (t * (sgn b * v i)))]
    have hfac : ∀ i, ∑ b : Bool, Real.exp (t * (sgn b * v i)) = 2 * Real.cosh (t * v i) := by
      intro i
      rw [Fintype.sum_bool, Real.cosh_eq]; simp only [sgn, if_true, Bool.false_eq_true, if_false]
      ring_nf
    simp_rw [hfac]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc,
      one_div, inv_mul_cancel₀ (by positivity), one_mul]
    calc ∏ i, Real.cosh (t * v i) ≤ ∏ i, Real.exp ((t * v i) ^ 2 / 2) :=
          prod_le_prod (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp (t ^ 2 * (∑ i, v i ^ 2) / 2) := by
          rw [← Real.exp_sum]; congr 1
          rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
      _ ≤ Real.exp (t ^ 2 * r ^ 2 / 2) := by
          apply Real.exp_le_exp.2
          have := hr v hv
          have ht : 0 ≤ t ^ 2 := sq_nonneg t
          nlinarith
  have hcore : ∀ t : ℝ, 0 < t → t * E ≤ Real.log P.card + t ^ 2 * r ^ 2 / 2 := by
    intro t ht
    have hjensen : Real.exp (t * E) ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, Real.exp (t * Zσ σ) := by
      have hc := (convexOn_exp).map_sum_le (t := (univ : Finset (Fin n → Bool)))
        (w := fun _ => 1 / (2 : ℝ) ^ n) (p := fun σ => t * Zσ σ)
        (fun _ _ => by positivity)
        (by rw [sum_const, card_univ, nsmul_eq_mul, hcard2]; field_simp)
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hc
      calc Real.exp (t * E)
          = Real.exp (∑ σ : Fin n → Bool, 1 / (2 : ℝ) ^ n * (t * Zσ σ)) := by
            congr 1; rw [hE, mul_sum, mul_sum]; apply sum_congr rfl; intro σ _; ring
        _ ≤ ∑ σ : Fin n → Bool, 1 / (2 : ℝ) ^ n * Real.exp (t * Zσ σ) := hc
        _ = _ := by rw [mul_sum]
    have hmax : ∀ σ, Real.exp (t * Zσ σ) ≤ ∑ v ∈ P, Real.exp (t * ∑ i, sgn (σ i) * v i) := by
      intro σ
      obtain ⟨v0, hv0, he⟩ := exists_mem_eq_sup' hP (fun v => ∑ i, sgn (σ i) * v i)
      simp only [hZσ]; rw [he]
      exact single_le_sum (f := fun v => Real.exp (t * ∑ i, sgn (σ i) * v i))
        (fun v _ => (Real.exp_pos _).le) hv0
    have hsum : (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, Real.exp (t * Zσ σ) ≤
        P.card * Real.exp (t ^ 2 * r ^ 2 / 2) := by
      calc (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, Real.exp (t * Zσ σ)
          ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∑ v ∈ P, Real.exp (t * ∑ i, sgn (σ i) * v i) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hmax σ) (by positivity)
        _ = ∑ v ∈ P, (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, Real.exp (t * ∑ i, sgn (σ i) * v i) := by
            rw [sum_comm, mul_sum]
        _ ≤ ∑ _v ∈ P, Real.exp (t ^ 2 * r ^ 2 / 2) := sum_le_sum fun v hv => hmgf v hv t
        _ = P.card * Real.exp (t ^ 2 * r ^ 2 / 2) := by rw [sum_const, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    have := hjensen.trans hsum
    have hlog := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp, Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  have hL0 : 0 ≤ Real.log P.card := Real.log_nonneg (by exact_mod_cast hP.card_pos)
  -- conclude
  by_contra hlt
  push Not at hlt
  have hRHS0 : 0 ≤ r * Real.sqrt (2 * Real.log P.card) := mul_nonneg hr0 (Real.sqrt_nonneg _)
  have hEpos : 0 < E := lt_of_le_of_lt hRHS0 hlt
  rcases hr0.eq_or_lt with hr | hr
  · have := hcore ((Real.log P.card + 1) / E) (by positivity)
    rw [← hr] at this
    have e : (Real.log P.card + 1) / E * E = Real.log P.card + 1 := by field_simp
    rw [e] at this
    norm_num at this
  rcases hL0.eq_or_lt with hL | hL
  · have := hcore (E / r ^ 2) (by positivity)
    rw [← hL] at this
    have e : (E / r ^ 2) ^ 2 * r ^ 2 / 2 = E / r ^ 2 * E / 2 := by field_simp
    rw [e] at this
    have : 0 < E / r ^ 2 * E := by positivity
    linarith
  set s := Real.sqrt (2 * Real.log P.card) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 2 * Real.log P.card := Real.sq_sqrt (by positivity)
  have := hcore (s / r) (by positivity)
  have e : (s / r) ^ 2 * r ^ 2 / 2 = Real.log P.card := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity), hs2]; ring
  rw [e] at this
  have h3 : s / r * (r * s) = s ^ 2 := by field_simp
  have : s / r * E ≤ s / r * (r * s) := by rw [h3, hs2]; linarith
  have := le_of_mul_le_mul_left this (by positivity)
  linarith


lemma ell2_of_linf {n : ℕ} (v : Fin n → ℝ) (a : ℝ) (h : ∀ i, |v i| ≤ a) :
    ∑ i, v i ^ 2 ≤ n * a ^ 2 := by
  calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * a ^ 2 := by simp

lemma sqrt_sum_sq_add {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (∑ i, (u i + v i) ^ 2) ≤ Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2) := by
  have key : ∀ w : Fin n → ℝ, Real.sqrt (∑ i, w i ^ 2) = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ := by
    intro w; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [key, key, key]
  have : (WithLp.toLp 2 (fun i => u i + v i) : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 u + WithLp.toLp 2 v := rfl
  rw [this]; exact norm_add_le _ _

lemma telescope (g : ℕ → ℝ) (N : ℕ) : ∑ k ∈ Icc 1 N, (g k - g (k - 1)) = g N - g 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih]; simp

end DUDAux

open DUDAux

theorem solution {n : ℕ} (hn : 1 ≤ n) (F : Set (Fin n → ℝ)) (hF : F.Nonempty)
    (ε : ℕ → ℝ) (hε : Antitone ε) (hεpos : ∀ k, 0 ≤ ε k)
    (hε0 : ∀ f ∈ F, Real.sqrt ((1 / n) * ∑ i, f i ^ 2) ≤ ε 0) (N : ℕ)
    (hcov : ∀ k ∈ Icc 1 N, ∃ C : Finset (Fin n → ℝ), ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ ε k) :
    let Ncov : ℝ → ℕ := fun δ => sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
      ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ δ}
    (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Fin n → ℝ) i) ≤
      2 * ∑ k ∈ Icc 1 N, (ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n) + ε N := by
  intro Ncov
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  haveI : Nonempty F := hF.to_subtype
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hcard2 : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
    simp [Fintype.card_bool]
  -- the summand is sgn
  have hsg : ∀ (σ : Fin n → Bool) i, (if σ i then (1 : ℝ) else -1) = sgn (σ i) := fun _ _ => rfl
  simp_rw [hsg]
  -- a priori bound by ε 0
  have hf0 : ∀ f ∈ F, ∑ i, f i ^ 2 ≤ n * ε 0 ^ 2 := by
    intro f hf
    have h := hε0 f hf
    have h' := (Real.sqrt_le_left (hεpos 0)).1 h
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR] at h'
    linarith
  have hsgn2 : ∀ σ : Fin n → Bool, ∑ i, sgn (σ i) ^ 2 = n := by
    intro σ; simp [sgn, apply_ite (fun x : ℝ => x ^ 2)]
  have hlin0 : ∀ (σ : Fin n → Bool) (v : Fin n → ℝ) (a : ℝ), 0 ≤ a → ∑ i, v i ^ 2 ≤ n * a ^ 2 →
      (1 / (n : ℝ)) * ∑ i, sgn (σ i) * v i ≤ a := by
    intro σ v a ha hv
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => sgn (σ i)) v
    rw [hsgn2] at h1
    have h2 : Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt n * a := by
      rw [← Real.sqrt_sq ha, ← Real.sqrt_mul hnR.le]; exact Real.sqrt_le_sqrt hv
    have h3 : Real.sqrt n * (Real.sqrt n * a) = n * a := by
      rw [← mul_assoc, Real.mul_self_sqrt hnR.le]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR]
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hbdd : ∀ σ : Fin n → Bool, BddAbove (Set.range fun f : F =>
      (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (f : Fin n → ℝ) i) :=
    fun σ => ⟨ε 0, Set.forall_mem_range.2 fun f => hlin0 σ f.1 (ε 0) (hεpos 0) (hf0 f.1 f.2)⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [zero_lt_one, Icc_eq_empty_of_lt, sum_empty, mul_zero, zero_add]
    calc (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
          (⨆ f : F, (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (f : Fin n → ℝ) i)
        ≤ (1 / (2 : ℝ) ^ n) * ∑ _σ : Fin n → Bool, ε 0 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ciSup_le fun f =>
            hlin0 σ f.1 (ε 0) (hεpos 0) (hf0 f.1 f.2)) (by positivity)
      _ = ε 0 := by rw [sum_const, nsmul_eq_mul, hcard2]; field_simp
  -- minimal covers
  have hex : ∀ k, ∃ C : Finset (Fin n → ℝ), k ∈ Icc 1 N →
      (C.card = Ncov (ε k) ∧ ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ ε k) := by
    intro k
    by_cases hk : k ∈ Icc 1 N
    · obtain ⟨C0, hC0⟩ := hcov k hk
      have hne : {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
          ∀ f ∈ F, ∃ c ∈ C, ∀ i, |f i - c i| ≤ ε k}.Nonempty := ⟨_, C0, rfl, hC0⟩
      obtain ⟨C, hCc, hCcov⟩ := Nat.sInf_mem hne
      exact ⟨C, fun _ => ⟨hCc, hCcov⟩⟩
    · exact ⟨∅, fun h => absurd h hk⟩
  choose C hC using hex
  have hπex : ∀ k (f : Fin n → ℝ), ∃ c : Fin n → ℝ, k ∈ Icc 1 N → f ∈ F →
      c ∈ C k ∧ ∀ i, |f i - c i| ≤ ε k := by
    intro k f
    by_cases hk : k ∈ Icc 1 N
    · by_cases hf : f ∈ F
      · obtain ⟨c, hc, hci⟩ := (hC k hk).2 f hf
        exact ⟨c, fun _ _ => ⟨hc, hci⟩⟩
      · exact ⟨0, fun _ h => absurd h hf⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose π hπ using hπex
  let ρ : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k f => if k = 0 then 0 else π k f
  let Cov : ℕ → Finset (Fin n → ℝ) := fun k => if k = 0 then {0} else C k
  let rad : ℕ → ℝ := fun k => Real.sqrt n * (ε k + ε (k - 1))
  let L : ℕ → Finset (Fin n → ℝ) := fun k =>
    (((Cov k) ×ˢ (Cov (k - 1))).filter (fun q => ∑ i, (q.1 i - q.2 i) ^ 2 ≤ rad k ^ 2)).image
      (fun q => q.1 - q.2)
  have hrad : ∀ k, rad k ^ 2 = n * (ε k + ε (k - 1)) ^ 2 := by
    intro k; simp only [rad]; rw [mul_pow, Real.sq_sqrt hnR.le]
  have hmemL : ∀ k ∈ Icc 1 N, ∀ f ∈ F, ρ k f - ρ (k - 1) f ∈ L k := by
    intro k hk f hf
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hρk : ρ k f = π k f := by simp only [ρ]; rw [if_neg (by omega)]
    apply mem_image.2
    refine ⟨(ρ k f, ρ (k - 1) f), mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · simp only [Cov]; rw [if_neg (by omega), hρk]; exact (hπ k f hk hf).1
    · by_cases h0 : k - 1 = 0
      · simp only [Cov, ρ]; rw [if_pos h0, if_pos h0]; exact mem_singleton_self _
      · have hk' : k - 1 ∈ Icc 1 N := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hk).2; omega⟩
        simp only [Cov, ρ]; rw [if_neg h0, if_neg h0]; exact (hπ (k - 1) f hk' hf).1
    · rw [hrad]
      by_cases h0 : k - 1 = 0
      · have hk1' : k = 1 := by omega
        have hρ0 : ρ (k - 1) f = 0 := by simp only [ρ]; rw [if_pos h0]
        rw [hρ0]
        simp only [Pi.zero_apply, sub_zero]
        have hd := sqrt_sum_sq_add (fun i => π k f i - f i) f
        simp only [sub_add_cancel] at hd
        have hA : Real.sqrt (∑ i, (π k f i - f i) ^ 2) ≤ Real.sqrt n * ε k := by
          rw [← Real.sqrt_sq (hεpos k), ← Real.sqrt_mul hnR.le]
          apply Real.sqrt_le_sqrt
          apply ell2_of_linf
          intro i; rw [abs_sub_comm]; exact (hπ k f hk hf).2 i
        have hB : Real.sqrt (∑ i, f i ^ 2) ≤ Real.sqrt n * ε 0 := by
          rw [← Real.sqrt_sq (hεpos 0), ← Real.sqrt_mul hnR.le]
          exact Real.sqrt_le_sqrt (hf0 f hf)
        have htot : Real.sqrt (∑ i, (ρ k f i) ^ 2) ≤ Real.sqrt n * (ε k + ε (k - 1)) := by
          rw [hρk, h0]; linarith
        have hsq := Real.sq_sqrt (sum_nonneg (s := univ) fun i _ => sq_nonneg (ρ k f i))
        have hn' : (Real.sqrt n * (ε k + ε (k - 1))) ^ 2 = n * (ε k + ε (k - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnR.le]
        rw [← hsq, ← hn']
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
      · have hk' : k - 1 ∈ Icc 1 N := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hk).2; omega⟩
        have hρk1 : ρ (k - 1) f = π (k - 1) f := by simp only [ρ]; rw [if_neg h0]
        rw [hρk, hρk1]
        apply ell2_of_linf
        intro i
        have h1 := (hπ k f hk hf).2 i
        have h2 := (hπ (k - 1) f hk' hf).2 i
        calc |π k f i - π (k - 1) f i| = |(f i - π (k - 1) f i) - (f i - π k f i)| := by ring_nf
          _ ≤ |f i - π (k - 1) f i| + |f i - π k f i| := abs_sub _ _
          _ ≤ ε k + ε (k - 1) := by linarith
  obtain ⟨f0, hf0mem⟩ := hF
  have hLne : ∀ k ∈ Icc 1 N, (L k).Nonempty := fun k hk => ⟨_, hmemL k hk f0 hf0mem⟩
  -- card estimates
  have hCpos : ∀ k ∈ Icc 1 N, 1 ≤ (C k).card := by
    intro k hk
    obtain ⟨c, hc, _⟩ := (hC k hk).2 f0 hf0mem
    exact card_pos.2 ⟨c, hc⟩
  have hcardL : ∀ k ∈ Icc 1 N, ((L k).card : ℝ) ≤ (Ncov (ε k) : ℝ) ^ 2 := by
    intro k hk
    have h1 : (L k).card ≤ (Cov k).card * (Cov (k - 1)).card :=
      (card_image_le).trans ((card_filter_le _ _).trans (card_product _ _).le)
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hCk : (Cov k).card = Ncov (ε k) := by simp only [Cov]; rw [if_neg (by omega)]; exact (hC k hk).1
    have h2 : (Cov (k - 1)).card ≤ Ncov (ε k) := by
      by_cases h0 : k - 1 = 0
      · simp only [Cov]; rw [if_pos h0, card_singleton, ← (hC k hk).1]; exact hCpos k hk
      · have hk' : k - 1 ∈ Icc 1 N := mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hk).2; omega⟩
        simp only [Cov]; rw [if_neg h0, (hC (k - 1) hk').1]
        apply Nat.sInf_le
        refine ⟨C k, (hC k hk).1, fun f hf => ?_⟩
        obtain ⟨c, hc, hci⟩ := (hC k hk).2 f hf
        exact ⟨c, hc, fun i => (hci i).trans (hε (Nat.sub_le k 1))⟩
    have : (L k).card ≤ Ncov (ε k) ^ 2 := by
      calc (L k).card ≤ (Cov k).card * (Cov (k - 1)).card := h1
        _ ≤ Ncov (ε k) * Ncov (ε k) := by rw [hCk]; exact Nat.mul_le_mul_left _ h2
        _ = Ncov (ε k) ^ 2 := by ring
    exact_mod_cast this
  -- Massart on each link
  have hlink : ∀ k (hk : k ∈ Icc 1 N), (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
      (1 / (n : ℝ)) * (L k).sup' (hLne k hk) (fun v => ∑ i, sgn (σ i) * v i) ≤
      2 * ((ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n)) := by
    intro k hk
    have hr0 : 0 ≤ rad k := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hεpos _) (hεpos _))
    have hM := massart (L k) (hLne k hk) (rad k) hr0 (fun v hv => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 hq).2)
    have hNk : (1 : ℝ) ≤ Ncov (ε k) := by rw [← (hC k hk).1]; exact_mod_cast hCpos k hk
    have hLpos : (0 : ℝ) < (L k).card := by exact_mod_cast (hLne k hk).card_pos
    have hlog : Real.log (L k).card ≤ 2 * Real.log (Ncov (ε k)) := by
      have := Real.log_le_log hLpos (hcardL k hk)
      rwa [Real.log_pow] at this
    have hlogN : 0 ≤ Real.log (Ncov (ε k)) := Real.log_nonneg hNk
    have hsq : Real.sqrt (2 * Real.log (L k).card) ≤ 2 * Real.sqrt (Real.log (Ncov (ε k))) := by
      rw [show (2 : ℝ) * Real.sqrt (Real.log (Ncov (ε k))) = Real.sqrt (4 * Real.log (Ncov (ε k))) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
          (1 / (n : ℝ)) * (L k).sup' (hLne k hk) (fun v => ∑ i, sgn (σ i) * v i)
        = (1 / (n : ℝ)) * ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
            (L k).sup' (hLne k hk) (fun v => ∑ i, sgn (σ i) * v i)) := by
          rw [← mul_sum]; ring
      _ ≤ (1 / (n : ℝ)) * (rad k * (2 * Real.sqrt (Real.log (Ncov (ε k))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hM.trans (mul_le_mul_of_nonneg_left hsq hr0)
      _ = 2 * ((ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n)) := by
          simp only [rad]
          rw [Real.sqrt_div' _ hnR.le]
          have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
          have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
          have h1 : (1 / (n : ℝ)) = 1 / (Real.sqrt n * Real.sqrt n) := by rw [hs]
          rw [h1]; field_simp
  -- pointwise chaining
  have hpt : ∀ σ : Fin n → Bool, (⨆ f : F, (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (f : Fin n → ℝ) i) ≤
      ε N + ∑ k ∈ (Icc 1 N).attach,
        (1 / (n : ℝ)) * (L k).sup' (hLne k k.2) (fun v => ∑ i, sgn (σ i) * v i) := by
    intro σ
    refine ciSup_le fun f => ?_
    have hfF := f.2
    set g := (f : Fin n → ℝ)
    have hNmem : N ∈ Icc 1 N := mem_Icc.2 ⟨hN, le_rfl⟩
    have hρN : ρ N g = π N g := by simp only [ρ]; rw [if_neg (by omega)]
    have htel : ∀ i, g i = (g i - ρ N g i) + ∑ k ∈ Icc 1 N, (ρ k g i - ρ (k - 1) g i) := by
      intro i
      rw [telescope (fun k => ρ k g i) N]
      simp [ρ]
    have hdec : (1 / (n : ℝ)) * ∑ i, sgn (σ i) * g i =
        (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (g i - ρ N g i) +
        ∑ k ∈ Icc 1 N, (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (ρ k g - ρ (k - 1) g) i := by
      conv_lhs => rw [show (fun i => sgn (σ i) * g i) = fun i => sgn (σ i) * ((g i - ρ N g i) +
        ∑ k ∈ Icc 1 N, (ρ k g i - ρ (k - 1) g i)) from funext fun i => by rw [← htel i]]
      simp only [mul_add, sum_add_distrib, mul_sum, Pi.sub_apply]
      rw [sum_comm (s := univ) (t := Icc 1 N)]
    rw [hdec]
    have hfirst : (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (g i - ρ N g i) ≤ ε N := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR]
      calc ∑ i, sgn (σ i) * (g i - ρ N g i) ≤ ∑ _i : Fin n, ε N := sum_le_sum fun i _ => by
            have h := (hπ N g hNmem hfF).2 i
            rw [← hρN] at h
            have : sgn (σ i) * (g i - ρ N g i) ≤ |g i - ρ N g i| := by
              calc sgn (σ i) * (g i - ρ N g i) ≤ |sgn (σ i) * (g i - ρ N g i)| := le_abs_self _
                _ = |g i - ρ N g i| := by rw [abs_mul]; cases σ i <;> simp [sgn]
            linarith
        _ = ε N * n := by simp [mul_comm]
    have hrest : ∑ k ∈ Icc 1 N, (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (ρ k g - ρ (k - 1) g) i ≤
        ∑ k ∈ (Icc 1 N).attach, (1 / (n : ℝ)) * (L k).sup' (hLne k k.2) (fun v => ∑ i, sgn (σ i) * v i) := by
      rw [← sum_attach (Icc 1 N)]
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_sup' (fun v => ∑ i, sgn (σ i) * v i) (hmemL k k.2 g hfF)
    linarith
  calc (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, sgn (σ i) * (f : Fin n → ℝ) i)
      ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, (ε N + ∑ k ∈ (Icc 1 N).attach,
          (1 / (n : ℝ)) * (L k).sup' (hLne k k.2) (fun v => ∑ i, sgn (σ i) * v i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hpt σ) (by positivity)
    _ = ε N + ∑ k ∈ (Icc 1 N).attach, (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
          (1 / (n : ℝ)) * (L k).sup' (hLne k k.2) (fun v => ∑ i, sgn (σ i) * v i) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add, sum_comm, mul_sum]
        congr 1
        rw [← card_univ, hcard2]; field_simp
    _ ≤ ε N + ∑ k ∈ (Icc 1 N).attach, 2 * ((ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n)) := by
        exact add_le_add_right (sum_le_sum fun (k : Icc 1 N) _ => hlink k.1 k.2) _
    _ = _ := by
        rw [sum_attach (Icc 1 N) (fun k => 2 * ((ε k + ε (k - 1)) * Real.sqrt (Real.log (Ncov (ε k)) / n))),
          ← mul_sum]
        ring
