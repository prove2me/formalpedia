-- Prove2me | solution 1 for IDPDilation.proposition_7_three_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:46.705867+00:00
-- url     : https://prove2.me/submissions/8b1f813a-1d4b-4cd1-922c-24195332738b

import Theorems.hex_0a.hex_8e.Thm_IDPDilation_observation_5
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

/-- Rationality: a lattice point on the segment between two distinct lattice points. -/
lemma p7t_rat {m : ℕ} (zA zB z : Fin m → ℤ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hz : castVec z = α • castVec zA + (1 - α) • castVec zB) (hne : zA ≠ zB) :
    ∃ k p : ℕ, 0 < k ∧ p ≤ k ∧ α = 1 - (p : ℝ) / k ∧ ∃ b : Fin m → ℤ,
      zB - zA = (k : ℤ) • b ∧ z = zA + (p : ℤ) • b := by
  have hl : ∀ l, ((z l - zA l : ℤ) : ℝ) = (1 - α) * ((zB l - zA l : ℤ) : ℝ) := by
    intro l
    have := congrFun hz l
    simp only [castVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    push_cast; rw [this]; ring
  obtain ⟨i0, hi0⟩ : ∃ i0, zA i0 ≠ zB i0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hδ : (zB i0 - zA i0 : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hi0)
  set q : ℚ := ((z i0 - zA i0 : ℤ) : ℚ) / ((zB i0 - zA i0 : ℤ) : ℚ) with hqdef
  have hqα : (q : ℝ) = 1 - α := by
    rw [hqdef]; push_cast
    have := hl i0; push_cast at this
    have hδ' : ((zB i0 : ℝ) - zA i0) ≠ 0 := by exact_mod_cast hδ
    rw [this]; field_simp
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ q := by rw [hqα]; linarith
    exact_mod_cast this
  have hq1 : q ≤ 1 := by
    have : (q : ℝ) ≤ 1 := by rw [hqα]; linarith
    exact_mod_cast this
  have hlq : ∀ l, ((z l - zA l : ℤ) : ℚ) = q * ((zB l - zA l : ℤ) : ℚ) := by
    intro l
    have h1 := hl l
    rw [← hqα] at h1
    exact_mod_cast h1
  have hden : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnumle : q.num ≤ q.den := by
    have := Rat.num_div_den q
    have h2 : (q.num : ℚ) ≤ q.den := by
      rw [← this] at hq1
      have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
      rwa [div_le_one hd] at hq1
    exact_mod_cast h2
  have hmul : ∀ l, (z l - zA l) * q.den = q.num * (zB l - zA l) := by
    intro l
    have h1 := hlq l
    have := Rat.num_div_den q
    rw [← this] at h1
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp at h1
    exact_mod_cast h1
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := q.reduced
    simpa [Int.gcd, Nat.coprime_comm] using this
  have hdvd : ∀ l, (q.den : ℤ) ∣ (zB l - zA l) := by
    intro l
    have : (q.den : ℤ) ∣ q.num * (zB l - zA l) := ⟨z l - zA l, by rw [← hmul l]; ring⟩
    exact hcop.dvd_of_dvd_mul_left this
  choose b hb using hdvd
  refine ⟨q.den, q.num.toNat, q.den_pos, ?_, ?_, b, ?_, ?_⟩
  · have := Int.toNat_of_nonneg hnum0; omega
  · have e1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      have := Int.toNat_of_nonneg hnum0; exact_mod_cast this
    rw [e1]
    have : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
    linarith
  · funext l; simp [hb l]
  · funext l
    have h1 := hmul l
    rw [hb l] at h1
    have : z l - zA l = q.num * b l := by
      have hd0 : (q.den : ℤ) ≠ 0 := ne_of_gt hden
      apply mul_right_cancel₀ hd0; linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg hnum0]
    linarith

def p7tW {K : ℕ} [NeZero K] (p : ℕ) (c : Fin K) : Finset (Fin K) :=
  Finset.univ.filter fun i => ((i - c : Fin K) : ℕ) < p

lemma p7tW_card {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (c : Fin K) : (p7tW p c).card = p := by
  have : (p7tW p c).card = (Finset.univ.filter fun d : Fin K => (d : ℕ) < p).card := by
    apply Finset.card_bij (fun i _ => i - c)
    · intro i hi; simpa [p7tW] using hi
    · intro i _ j _ h; simpa using h
    · intro d hd; exact ⟨d + c, by simpa [p7tW] using hd, by simp⟩
  rw [this, Fin.card_filter_val_lt]; omega

lemma p7tW_count {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (i : Fin K) :
    (Finset.univ.filter fun c : Fin K => i ∈ p7tW p c).card = p := by
  have : (Finset.univ.filter fun c : Fin K => i ∈ p7tW p c).card =
      (Finset.univ.filter fun d : Fin K => (d : ℕ) < p).card := by
    apply Finset.card_bij (fun c _ => i - c)
    · intro c hc; simpa [p7tW] using hc
    · intro c _ c' _ h; simpa using h
    · intro d hd; exact ⟨i - d, by simpa [p7tW] using hd, by simp⟩
  rw [this, Fin.card_filter_val_lt]; omega

lemma p7tW_double {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (v : Fin K → ℤ) :
    ∑ c, ∑ i ∈ p7tW p c, v i = (p : ℤ) * ∑ i, v i := by
  classical
  have h1 : ∀ c : Fin K, ∑ i ∈ p7tW p c, v i = ∑ i, if i ∈ p7tW p c then v i else 0 := by
    intro c; rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, p7tW_count p hp i, nsmul_eq_mul, mul_comm]

/-- Coordinate estimate with segment convexity only; also locates the window points. -/
lemma p7t_coord {K : ℕ} [NeZero K] (p : ℕ) (hp : p ≤ K) (gj : ℝ → ℝ) (a bB : ℤ)
    (hseg : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      gj ((1 - μ) * a + μ * bB) ≤ (1 - μ) * gj a + μ * gj bB)
    (v : Fin K → ℤ)
    (hconf : ∀ i, 0 ≤ v i * (bB - a)) (hv : ∀ i, |v i| ≤ |bB - a|)
    (hsum : ∑ i, v i = bB - a) :
    (∀ c, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧
      ((a + ∑ i ∈ p7tW p c, v i : ℤ) : ℝ) = (1 - μ) * a + μ * bB) ∧
    ∑ c, gj ((a + ∑ i ∈ p7tW p c, v i : ℤ) : ℝ) ≤
      ((K : ℝ) - p) * gj (a : ℝ) + (p : ℝ) * gj (bB : ℝ) := by
  classical
  by_cases hy : bB - a = 0
  · have hv0 : ∀ i, v i = 0 := fun i => abs_nonpos_iff.mp (by simpa [hy] using hv i)
    have hab : bB = a := by linarith
    refine ⟨fun c => ⟨0, le_refl _, zero_le_one, by simp [hv0]⟩, ?_⟩
    simp only [hv0, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hab]
    ring_nf; rfl
  · set y : ℝ := ((bB - a : ℤ) : ℝ) with hydef
    have hy0 : y ≠ 0 := by simp [hydef]; exact_mod_cast hy
    have hy2 : 0 < y * y := mul_self_pos.mpr hy0
    let t : Fin K → ℤ := fun c => ∑ i ∈ p7tW p c, v i
    let μ : Fin K → ℝ := fun c => (t c : ℝ) / y
    have ht1 : ∀ c, 0 ≤ (t c : ℝ) * y := by
      intro c
      have : 0 ≤ t c * (bB - a) := by
        simp only [t, Finset.sum_mul]; exact Finset.sum_nonneg fun i _ => hconf i
      simp only [hydef]; exact_mod_cast this
    have ht2 : ∀ c, 0 ≤ (y - t c) * y := by
      intro c
      have hs := Finset.sum_sdiff (s₁ := p7tW p c) (s₂ := Finset.univ) (f := v)
        (Finset.subset_univ _)
      have : 0 ≤ ((bB - a) - t c) * (bB - a) := by
        have e : (bB - a) - t c = ∑ i ∈ Finset.univ \ p7tW p c, v i := by
          simp only [t]; rw [← hsum]; linarith
        rw [e, Finset.sum_mul]; exact Finset.sum_nonneg fun i _ => hconf i
      have h' : (0:ℝ) ≤ (((bB - a - t c) * (bB - a) : ℤ) : ℝ) := by exact_mod_cast this
      simp only [hydef]; push_cast at h' ⊢; linarith
    have hμ0 : ∀ c, 0 ≤ μ c := by
      intro c; simp only [μ]
      have : (t c : ℝ) / y = (t c : ℝ) * y / (y * y) := by field_simp
      rw [this]; exact div_nonneg (ht1 c) hy2.le
    have hμ1 : ∀ c, μ c ≤ 1 := by
      intro c
      have : 0 ≤ 1 - μ c := by
        simp only [μ]
        have : 1 - (t c : ℝ) / y = (y - t c) * y / (y * y) := by field_simp
        rw [this]; exact div_nonneg (ht2 c) hy2.le
      linarith
    have hpt : ∀ c, ((a + t c : ℤ) : ℝ) = (1 - μ c) * a + μ c * bB := by
      intro c; simp only [μ]
      have : (bB : ℝ) - a = y := by simp [hydef]
      rw [show (1 - (t c : ℝ) / y) * a + (t c : ℝ) / y * bB = a + (t c : ℝ) / y * (bB - a) by ring,
        this, div_mul_cancel₀ _ hy0]
      push_cast; ring
    refine ⟨fun c => ⟨μ c, hμ0 c, hμ1 c, hpt c⟩, ?_⟩
    have hstep : ∀ c, gj ((a + t c : ℤ) : ℝ) ≤ (1 - μ c) * gj a + μ c * gj bB := by
      intro c; rw [hpt c]; exact hseg (μ c) (hμ0 c) (hμ1 c)
    have hμsum : ∑ c, μ c = p := by
      simp only [μ, ← Finset.sum_div]
      have : (∑ c, (t c : ℝ)) = p * y := by
        have := p7tW_double p hp v
        simp only [t]; rw [hsum] at this; simp only [hydef]; exact_mod_cast this
      rw [this]; field_simp
    calc ∑ c, gj ((a + ∑ i ∈ p7tW p c, v i : ℤ) : ℝ) = ∑ c, gj ((a + t c : ℤ) : ℝ) := rfl
      _ ≤ ∑ c, ((1 - μ c) * gj a + μ c * gj bB) := Finset.sum_le_sum fun c _ => hstep c
      _ = (K : ℝ) * gj a - (∑ c, μ c) * gj a + (∑ c, μ c) * gj bB := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
          simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((K : ℝ) - p) * gj (a : ℝ) + (p : ℝ) * gj (bB : ℝ) := by rw [hμsum]; ring

/-- Averaging with segment convexity (the core (8)–(9) of Lig26 Prop. 7). -/
lemma p7t_avg (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (r zA zB b : Fin m → ℤ) (k p : ℕ) (hk : 0 < k) (hpk : p ≤ k)
    (hb : zB - zA = (k : ℤ) • b) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • zA)
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • zB)
    (g : Fin n → ℝ → ℝ)
    (hseg : ∀ j, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      g j ((1 - μ) * xA j + μ * xB j) ≤ (1 - μ) * g j (xA j) + μ * g j (xB j)) :
    ∃ x : Fin n → ℤ, (fun i => ∑ j, A i j * x j) = r + (M : ℤ) • (zA + (p : ℤ) • b) ∧
      (∀ j, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ (x j : ℝ) = (1 - μ) * xA j + μ * xB j) ∧
      ∑ j, g j (x j) ≤
        (1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j) := by
  classical
  have : NeZero k := ⟨by omega⟩
  set y := xB - xA with hydef
  have hy : (fun i => ∑ j, A i j * y j) = ((k * M : ℕ) : ℤ) • b := by
    funext i
    have h1 := congrFun hxA i; have h2 := congrFun hxB i; have h3 := congrFun hb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h1 h2 h3 ⊢
    simp only [hydef, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2]
    push_cast; linear_combination (M : ℤ) * h3
  obtain ⟨xs, hconf, hxsA, hsum⟩ :=
    IDPDilation.observation_5 cls M hM hIDP hcls A hA y k hk b hy
  let xw : Fin k → Fin n → ℤ := fun c => xA + ∑ i ∈ p7tW p c, xs i
  have hfeas : ∀ c, (fun a => ∑ j, A a j * xw c j) = r + (M : ℤ) • (zA + (p : ℤ) • b) := by
    intro c; funext a
    have h1 := congrFun hxA a
    simp only [xw, Pi.add_apply, Finset.sum_apply, mul_add, Finset.sum_add_distrib, h1,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, A a j * xs i j = (M : ℤ) * b a := fun i => by
      have := congrFun (hxsA i) a; simpa using this
    simp only [this, Finset.sum_const, p7tW_card p hpk c, nsmul_eq_mul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcoord : ∀ j, (∀ c, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧
      (xw c j : ℝ) = (1 - μ) * xA j + μ * xB j) ∧ ∑ c, g j (xw c j : ℝ) ≤
      ((k : ℝ) - p) * g j (xA j) + (p : ℝ) * g j (xB j) := by
    intro j
    have := p7t_coord p hpk (g j) (xA j) (xB j) (hseg j) (fun i => xs i j)
      (fun i => by simpa [hydef] using (hconf i j).1)
      (fun i => by simpa [hydef] using (hconf i j).2)
      (by have := congrFun hsum j; simpa [hydef, Finset.sum_apply] using this)
    simpa [xw, Finset.sum_apply] using this
  have htot : ∑ c, ∑ j, g j (xw c j : ℝ) ≤
      ((k : ℝ) - p) * ∑ j, g j (xA j) + (p : ℝ) * ∑ j, g j (xB j) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (hcoord j).2
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hcon
  push Not at hcon
  have hlt : ∀ c, (1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j) <
      ∑ j, g j (xw c j : ℝ) := fun c => hcon (xw c) (hfeas c) (fun j => (hcoord j).1 c)
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun c _ => hlt c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have e : (k : ℝ) * ((1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j)) =
      ((k : ℝ) - p) * ∑ j, g j (xA j) + (p : ℝ) * ∑ j, g j (xB j) := by
    field_simp
  linarith

lemma p7t_coe_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma p7t_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal) (h : ∀ i, g i ≠ ⊥) :
    ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact EReal.add_ne_bot_iff.mpr ⟨h a, ih⟩

lemma p7t_term_ne_top {n : ℕ} (g : Fin n → EReal) (hbot : ∀ j, g j ≠ ⊥)
    (h : ∑ j, g j ≠ ⊤) (j : Fin n) : g j ≠ ⊤ := by
  classical
  intro hj; apply h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj,
    EReal.top_add_of_ne_bot (p7t_sum_ne_bot _ _ hbot)]

lemma p7t_seg {n : ℕ} (f : SepConvexExt n) (j : Fin n) (a b ga gb : ℝ)
    (ha : f.coord j a = (ga : EReal)) (hb : f.coord j b = (gb : EReal))
    (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    f.coord j ((1 - μ) * a + μ * b) ≤ (((1 - μ) * ga + μ * gb : ℝ) : EReal) := by
  have := f.convex_epi j (x := (a, ga)) (y := (b, gb))
    (by simp only [Set.mem_ofPred_eq, ha, le_refl])
    (by simp only [Set.mem_ofPred_eq, hb, le_refl])
    (a := 1 - μ) (b := μ) (by linarith) h0 (by ring)
  simpa [smul_eq_mul] using this

lemma p7t_fin {n : ℕ} (f : SepConvexExt n) (j : Fin n) (x : ℝ) (c : ℝ)
    (h : f.coord j x ≤ (c : EReal)) :
    f.coord j x = ((f.coord j x).toReal : EReal) ∧ (f.coord j x).toReal ≤ c := by
  have ht : f.coord j x ≠ ⊤ := fun e => by rw [e] at h; simp at h
  have e := (EReal.coe_toReal ht (f.no_bot j x)).symm
  refine ⟨e, ?_⟩
  rw [e] at h; exact_mod_cast h

theorem solution (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (f : SepConvexExt n) (r : Fin m → ℤ) (zA zB z : Fin m → ℤ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hz : castVec z = α • castVec zA + (1 - α) • castVec zB) (tA tB : ℝ)
    (htA : valueFn A f r M zA ≤ (tA : EReal)) (htB : valueFn A f r M zB ≤ (tB : EReal)) :
    valueFn A f r M z ≤ ((α * tA + (1 - α) * tB : ℝ) : EReal) := by
  classical
  by_cases hne : zA = zB
  · subst hne
    have hzz : z = zA := by
      funext l
      have := congrFun hz l
      simp only [castVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      have : (z l : ℝ) = zA l := by rw [this]; ring
      exact_mod_cast this
    subst hzz
    have h1 : α * (tA - min tA tB) ≥ 0 := mul_nonneg hα0 (by linarith [min_le_left tA tB])
    have h2 : (1 - α) * (tB - min tA tB) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith [min_le_right tA tB])
    have hmin : valueFn A f r M z ≤ ((min tA tB : ℝ) : EReal) := by
      rcases le_total tA tB with hab | hab
      · rw [min_eq_left hab]; exact htA
      · rw [min_eq_right hab]; exact htB
    exact hmin.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
  obtain ⟨k, p, hk, hpk, hαeq, b, hb, hzb⟩ := p7t_rat zA zB z α hα0 hα1 hz hne
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  -- near-optimal solutions
  have key : ∀ ε : ℝ, 0 < ε →
      valueFn A f r M z ≤ ((α * tA + (1 - α) * tB + ε : ℝ) : EReal) := by
    intro ε hε
    have hgetA : ∀ (w : Fin m → ℤ) (t : ℝ), valueFn A f r M w ≤ (t : EReal) →
        ∃ x : Fin n → ℤ, (fun i => ∑ j, A i j * x j) = r + (M : ℤ) • w ∧
          (∀ j, f.coord j (x j) = ((f.coord j (x j)).toReal : EReal)) ∧
          ∑ j, (f.coord j (x j)).toReal < t + ε := by
      intro w t ht
      have hlt : valueFn A f r M w < ((t + ε : ℝ) : EReal) :=
        lt_of_le_of_lt ht (EReal.coe_lt_coe_iff.mpr (by linarith))
      unfold valueFn at hlt
      rw [sInf_lt_iff] at hlt
      obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ := hlt
      have hfin : ∀ j, f.coord j (x j) ≠ ⊤ := by
        have := p7t_term_ne_top (fun j => f.coord j (castVec x j)) (fun j => f.no_bot j _)
          (by intro e; unfold SepConvexExt.eval at hv; rw [e] at hv; simp at hv)
        simpa [castVec] using this
      have he : ∀ j, f.coord j (x j) = ((f.coord j (x j)).toReal : EReal) :=
        fun j => (EReal.coe_toReal (hfin j) (f.no_bot j _)).symm
      refine ⟨x, ?_, he, ?_⟩
      · rw [hx]; funext i; simp [Nat.cast_smul_eq_nsmul]
      · unfold SepConvexExt.eval at hv
        have : (f.eval (castVec x)) = ((∑ j, (f.coord j (x j)).toReal : ℝ) : EReal) := by
          unfold SepConvexExt.eval; rw [p7t_coe_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa [castVec] using he j
        unfold SepConvexExt.eval at this
        rw [this] at hv; exact_mod_cast hv
    obtain ⟨xA, hxA, heA, hltA⟩ := hgetA zA tA htA
    obtain ⟨xB, hxB, heB, hltB⟩ := hgetA zB tB htB
    let g : Fin n → ℝ → ℝ := fun j x => (f.coord j x).toReal
    have hseg : ∀ j, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
        g j ((1 - μ) * xA j + μ * xB j) ≤ (1 - μ) * g j (xA j) + μ * g j (xB j) := by
      intro j μ h0 h1
      exact (p7t_fin f j _ _ (p7t_seg f j _ _ _ _ (heA j) (heB j) μ h0 h1)).2
    obtain ⟨xs, hfeas, hsegx, hval⟩ :=
      p7t_avg cls M hM hIDP hcls A hA r zA zB b k p hk hpk hb xA xB hxA hxB g hseg
    have hes : ∀ j, f.coord j (xs j) = ((g j (xs j) : ℝ) : EReal) := by
      intro j
      obtain ⟨μ, h0, h1, hμ⟩ := hsegx j
      rw [hμ]
      exact (p7t_fin f j _ _ (p7t_seg f j _ _ _ _ (heA j) (heB j) μ h0 h1)).1
    have hle : valueFn A f r M z ≤ f.eval (castVec xs) := by
      apply sInf_le
      refine ⟨xs, ?_, rfl⟩
      rw [hfeas, hzb]; funext i; simp [Nat.cast_smul_eq_nsmul]
    have heval : f.eval (castVec xs) = ((∑ j, g j (xs j) : ℝ) : EReal) := by
      unfold SepConvexExt.eval; rw [p7t_coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa [castVec] using hes j
    rw [heval] at hle
    refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hα' : 1 - (p : ℝ) / k = α := by linarith
    have hp' : (p : ℝ) / k = 1 - α := by linarith
    rw [hα', hp'] at hval
    have e1 : α * ∑ j, g j (xA j) ≤ α * (tA + ε) :=
      mul_le_mul_of_nonneg_left (le_of_lt hltA) hα0
    have e2 : (1 - α) * ∑ j, g j (xB j) ≤ (1 - α) * (tB + ε) :=
      mul_le_mul_of_nonneg_left (le_of_lt hltB) (by linarith)
    have : α * (tA + ε) + (1 - α) * (tB + ε) = α * tA + (1 - α) * tB + ε := by ring
    linarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  induction a using EReal.rec with
  | bot => exact absurd ha (not_lt_bot)
  | top => exact le_top
  | coe a' =>
    have ha' : α * tA + (1 - α) * tB < a' := EReal.coe_lt_coe_iff.mp ha
    have := key (a' - (α * tA + (1 - α) * tB)) (by linarith)
    simpa using this
