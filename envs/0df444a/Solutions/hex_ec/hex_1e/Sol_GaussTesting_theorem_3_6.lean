-- Prove2me | solution 1 for GaussTesting.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:57:33.207127+00:00
-- url     : https://prove2.me/submissions/8e1fca4b-d78e-4330-89e7-8ae539c65248

import Definitions.hex_af.hex_28.Def_GaussTesting_algorithm1
import Definitions.hex_49.hex_e1.Def_GaussTesting_IsTester
import Theorems.hex_2a.hex_ef.Thm_GaussTesting_lemma_2_14

open GaussTesting

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- lower binomial tail `P[Bin(t,p) ≤ J]` -/
noncomputable def g36_B (t J : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j)

lemma g36_B_zero (t : ℕ) (p : ℝ) : g36_B t 0 p = (1 - p) ^ t := by
  simp [g36_B]

lemma g36_B0 (J : ℕ) (p : ℝ) : g36_B 0 J p = 1 := by
  unfold g36_B
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos J)) h

lemma g36_B_succ (t J : ℕ) (p : ℝ) :
    g36_B (t + 1) (J + 1) p = p * g36_B t J p + (1 - p) * g36_B t (J + 1) p := by
  unfold g36_B
  rw [Finset.sum_range_succ' (fun j => ((t + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (t + 1 - j))]
  rw [Finset.sum_range_succ' (fun j => (t.choose j : ℝ) * p ^ j * (1 - p) ^ (t - j)) (J + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, one_mul, Nat.sub_zero]
  have h1 : ∀ i, (((t.choose i : ℝ) + (t.choose (i + 1) : ℝ)) * p ^ (i + 1) *
      (1 - p) ^ (t + 1 - (i + 1))) =
      p * ((t.choose i : ℝ) * p ^ i * (1 - p) ^ (t - i)) +
        (1 - p) * ((t.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - (i + 1))) := by
    intro i
    rw [Nat.add_sub_add_right]
    by_cases hi : i + 1 ≤ t
    · have : t - i = (t - (i + 1)) + 1 := by omega
      rw [this]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < i + 1)]
      simp
      ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma g36_B_mono (t J : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    g36_B t J p ≤ g36_B t (J + 1) p := by
  unfold g36_B
  rw [Finset.sum_range_succ _ (J + 1)]
  have : 0 ≤ (t.choose (J + 1) : ℝ) * p ^ (J + 1) * (1 - p) ^ (t - (J + 1)) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  linarith

lemma g36_B_anti : ∀ (t J : ℕ) (p p' : ℝ), 0 ≤ p → p ≤ p' → p' ≤ 1 → g36_B t J p' ≤ g36_B t J p
  | 0, J, p, p', _, _, _ => by rw [g36_B0, g36_B0]
  | t + 1, 0, p, p', h0, hpp, h1 => by
    rw [g36_B_zero, g36_B_zero]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  | t + 1, J + 1, p, p', h0, hpp, h1 => by
    rw [g36_B_succ, g36_B_succ]
    have i1 := g36_B_anti t J p p' h0 hpp h1
    have i2 := g36_B_anti t (J + 1) p p' h0 hpp h1
    have m1 := g36_B_mono t J p' (by linarith) h1
    have hp1 : 0 ≤ 1 - p := by linarith
    nlinarith [mul_le_mul_of_nonneg_left i1 h0, mul_le_mul_of_nonneg_left i2 hp1,
      mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr m1)]

/-- the acceptance region sum -/
noncomputable def g36_L (t : ℕ) (θ q : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (t + 1)).filter (fun j : ℕ => (j : ℝ) / t ≤ θ),
    (t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)

/-- the rejection region sum -/
noncomputable def g36_U (t : ℕ) (θ q : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (t + 1)).filter (fun j : ℕ => θ < (j : ℝ) / t),
    (t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)

lemma g36_LU (t : ℕ) (θ q : ℝ) : g36_L t θ q + g36_U t θ q = 1 := by
  unfold g36_L g36_U
  have h := Finset.sum_filter_add_sum_filter_not (Finset.range (t + 1))
    (fun j : ℕ => (j : ℝ) / t ≤ θ) (fun j => (t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j))
  simp only [not_le] at h
  rw [h]
  have := (add_pow q (1 - q) t).symm
  rw [add_sub_cancel, one_pow] at this
  refine Eq.trans ?_ this
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma g36_L_eq (t : ℕ) (ht : 0 < t) (θ q : ℝ) (hθ : 0 ≤ θ) :
    g36_L t θ q = g36_B t ⌊θ * t⌋₊ q := by
  unfold g36_L g36_B
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have := hj.2
    rw [div_le_iff₀ htR] at this
    exact this
  · intro j hj hjn
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [Finset.mem_filter, Finset.mem_range] at hjn
    have hjt : ¬ j < t + 1 := by
      intro h
      apply hjn
      refine ⟨h, ?_⟩
      rw [div_le_iff₀ htR]
      have := Nat.floor_le (mul_nonneg hθ htR.le)
      calc (j : ℝ) ≤ (⌊θ * t⌋₊ : ℝ) := by exact_mod_cast hj
        _ ≤ θ * t := this
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma g36_L_anti (t : ℕ) (ht : 0 < t) (θ p p' : ℝ) (h0 : 0 ≤ p) (hpp : p ≤ p') (h1 : p' ≤ 1) :
    g36_L t θ p' ≤ g36_L t θ p := by
  by_cases hθ : θ < 0
  · have hempty : (Finset.range (t + 1)).filter (fun j : ℕ => (j : ℝ) / t ≤ θ) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _ hj
      have : (0 : ℝ) ≤ (j : ℝ) / t := by positivity
      linarith
    unfold g36_L
    rw [hempty]
    simp
  · push Not at hθ
    rw [g36_L_eq t ht θ p hθ, g36_L_eq t ht θ p' hθ]
    exact g36_B_anti t _ p p' h0 hpp h1

/-- subsets of rounds versus outcome vectors -/
def g36_e (t : ℕ) : (Fin t → Bool) ≃ Finset (Fin t) where
  toFun s := Finset.univ.filter (fun i => s i = false)
  invFun S i := decide (i ∉ S)
  left_inv s := by
    funext i
    cases h : s i <;> simp [h]
  right_inv S := by
    ext i
    simp

lemma g36_sum (t : ℕ) (θ a : ℝ) :
    (∑ s : Fin t → Bool, if decide ((((Finset.univ.filter (fun i => s i = false)).card : ℕ) : ℝ) / t ≤ θ)
      then ∏ i, (if s i then a else 1 - a) else 0) = g36_L t θ (1 - a) := by
  rw [← (g36_e t).symm.sum_comp]
  have hS : ∀ S : Finset (Fin t), ((Finset.univ.filter (fun i => (g36_e t).symm S i = false)).card)
      = S.card := by
    intro S
    congr 1
    ext i
    simp [g36_e]
  have hP : ∀ S : Finset (Fin t), (∏ i, (if (g36_e t).symm S i then a else 1 - a)) =
      (1 - a) ^ S.card * a ^ (t - S.card) := by
    intro S
    have : ∀ i, (if (g36_e t).symm S i then a else 1 - a) = if i ∈ S then 1 - a else a := by
      intro i
      by_cases h : i ∈ S <;> simp [g36_e, h]
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun x : Fin t => x ∈ S)) = S := by
      ext x; simp
    have h2 : (Finset.univ.filter (fun x : Fin t => x ∉ S)) = Sᶜ := by
      ext x; simp
    rw [h1, h2, Finset.card_compl, Fintype.card_fin]
  simp only [hS, hP]
  have hsum := Finset.sum_powerset_apply_card
    (fun m => if decide ((m : ℝ) / t ≤ θ) then (1 - a) ^ m * a ^ (t - m) else 0)
    (x := (Finset.univ : Finset (Fin t)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hsum
  rw [hsum]
  unfold g36_L
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [decide_eq_true_eq, nsmul_eq_mul, sub_sub_cancel]
  split_ifs <;> ring

/-- **Theorem 3.6 (Tolerant testing sample complexity).** Let `𝒞 ⊂ ℋ` be nonempty. Suppose the rejection
probability `q(ψ) = 1 − ⟨ψ^{⊗k}|E|ψ^{⊗k}⟩` of a base property tester on `k` copies (accepting effect `E`)
satisfies `α₂ dist(ψ, 𝒞)² ≤ q(ψ) ≤ α₁ dist(ψ, 𝒞)²` for all pure states (3.46), with `α₁ ≥ 1` and
`0 < α₂ ≤ 1/2`. Then Algorithm 1 is a `kt`-copy `(ε₁, ε₂, δ)`-tester for `𝒞` provided `ε₂ > βε₁` with
`β = √(α₁/α₂)` and `t = O(log(1/δ)/(α₂(ε₂ − βε₁)²))`.

Source: Iyer, O'Gorman, Parekh, Thompson, Zhao, *Optimal testing of fermionic and bosonic Gaussian states*, arXiv:2609.39113 (sha256 6683e57b…), Theorem 3.6, eq. (3.46), p.27; Algorithm 1, p.28.

**Formalization Note.** "`t = O(·)`" is pinned as one absolute constant `A` (independent of `ι, k, E, 𝒞,
α₁, α₂, δ, ε₁, ε₂`) such that Algorithm 1 is correct for every `t ≥ A·log(1/δ)/(α₂(ε₂ − βε₁)²)`. The
ranges `0 < δ < 1/2` and `0 ≤ ε₁ < ε₂ ≤ 1` are the input conditions of Algorithm 1 (p.28). Algorithm 1
with `t` rounds uses `k·t` copies by construction. -/
theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type*} {k : ℕ} (C : Set (Ell2 ι))
      (E : Ell2 (Fin k → ι) →L[ℂ] Ell2 (Fin k → ι)) (hE₀ : E.IsPositive) (hE₁ : (1 - E).IsPositive)
      (α₁ α₂ : ℝ), C.Nonempty → (∀ φ ∈ C, ‖φ‖ = 1) → 1 ≤ α₁ → 0 < α₂ → α₂ ≤ 1 / 2 →
      (∀ ψ : Ell2 ι, ‖ψ‖ = 1 →
        α₂ * distTo ψ C ^ 2 ≤ 1 - (inner ℂ (tpow k ψ) (E (tpow k ψ))).re ∧
          1 - (inner ℂ (tpow k ψ) (E (tpow k ψ))).re ≤ α₁ * distTo ψ C ^ 2) →
      ∀ (δ ε₁ ε₂ : ℝ), 0 < δ → δ < 1 / 2 → 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ ≤ 1 →
        Real.sqrt (α₁ / α₂) * ε₁ < ε₂ →
        ∀ t : ℕ, A * Real.log (1 / δ) / (α₂ * (ε₂ - Real.sqrt (α₁ / α₂) * ε₁) ^ 2) ≤ t →
          IsTester C (algorithm1 E hE₀ hE₁ t ε₁ ε₂ α₁ α₂) ε₁ ε₂ δ
:= by
  obtain ⟨A, hA, hlem⟩ := GaussTesting.lemma_2_14
  refine ⟨A, hA, ?_⟩
  intro ι k C E hE₀ hE₁ α₁ α₂ hCne hCunit hα₁ hα₂ hα₂' hyp δ ε₁ ε₂ hδ hδ' hε₁ hε₁₂ hε₂ hβ t ht
  set q₁ := α₁ * ε₁ ^ 2 with hq₁
  set q₂ := α₂ * ε₂ ^ 2 with hq₂
  set θ := threshold q₁ q₂ with hθ
  have hε₂0 : 0 ≤ ε₂ := le_trans hε₁ hε₁₂.le
  have hsα₂ : 0 < Real.sqrt α₂ := Real.sqrt_pos.mpr hα₂
  have hs1 : Real.sqrt q₁ = Real.sqrt α₁ * ε₁ := by
    rw [hq₁, Real.sqrt_mul (by linarith), Real.sqrt_sq hε₁]
  have hs2 : Real.sqrt q₂ = Real.sqrt α₂ * ε₂ := by
    rw [hq₂, Real.sqrt_mul hα₂.le, Real.sqrt_sq hε₂0]
  have hsdiv : Real.sqrt (α₁ / α₂) = Real.sqrt α₁ / Real.sqrt α₂ := by
    rw [Real.sqrt_div' α₁ hα₂.le]
  have hdiff : Real.sqrt q₂ - Real.sqrt q₁ = Real.sqrt α₂ * (ε₂ - Real.sqrt (α₁ / α₂) * ε₁) := by
    rw [hs1, hs2, hsdiv]
    field_simp
  have hgap : 0 < ε₂ - Real.sqrt (α₁ / α₂) * ε₁ := by linarith
  have hdiff2 : (Real.sqrt q₂ - Real.sqrt q₁) ^ 2 = α₂ * (ε₂ - Real.sqrt (α₁ / α₂) * ε₁) ^ 2 := by
    rw [hdiff, mul_pow, Real.sq_sqrt hα₂.le]
  have hq12 : q₁ < q₂ := by
    have h1 : Real.sqrt q₁ < Real.sqrt q₂ := by
      have := mul_pos hsα₂ hgap
      linarith [hdiff]
    have hq1n : 0 ≤ q₁ := by positivity
    exact (Real.sqrt_lt_sqrt_iff hq1n).mp h1
  have hq10 : 0 ≤ q₁ := by positivity
  have hq20 : 0 ≤ q₂ := by positivity
  have hq21 : q₂ ≤ 1 := by
    have : ε₂ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have ht' : A * Real.log (1 / δ) / (Real.sqrt q₂ - Real.sqrt q₁) ^ 2 ≤ t := by
    rw [hdiff2]; exact ht
  obtain ⟨hU, hL⟩ := hlem q₁ q₂ δ t hq10 hq12 hq21 hδ (by linarith) ht'
  have htpos : 0 < t := by
    have hlog : 0 < Real.log (1 / δ) := by
      apply Real.log_pos
      rw [lt_one_div (by norm_num) hδ]
      linarith
    have hden : 0 < α₂ * (ε₂ - Real.sqrt (α₁ / α₂) * ε₁) ^ 2 := by positivity
    have : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
    exact_mod_cast this
  intro ψ hψ
  set T := algorithm1 E hE₀ hE₁ t ε₁ ε₂ α₁ α₂ with hT
  have hacc : T.acceptProb ψ = g36_L t θ (1 - T.roundAccept ψ) := by
    unfold BlockTester.acceptProb
    exact g36_sum t θ (T.roundAccept ψ)
  have hra : T.roundAccept ψ = (inner ℂ (tpow k ψ) (E (tpow k ψ))).re := rfl
  have ha0 : 0 ≤ T.roundAccept ψ := by
    rw [hra]
    exact hE₀.re_inner_nonneg_right _
  obtain ⟨hlo, hhi⟩ := hyp ψ hψ
  rw [← hra] at hlo hhi
  have hd0 : 0 ≤ distTo ψ C := by
    unfold distTo
    apply Real.sInf_nonneg
    rintro x ⟨φ, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hU' : g36_U t θ q₁ ≤ δ := hU
  have hL' : g36_L t θ q₂ ≤ δ := hL
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have hp0 : 0 ≤ 1 - T.roundAccept ψ := le_trans (by positivity) hlo
    have hpq : 1 - T.roundAccept ψ ≤ q₁ := by
      have : distTo ψ C ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hd0 hd 2
      calc 1 - T.roundAccept ψ ≤ α₁ * distTo ψ C ^ 2 := hhi
        _ ≤ α₁ * ε₁ ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have hanti := g36_L_anti t htpos θ (1 - T.roundAccept ψ) q₁ hp0 hpq (by linarith)
    have h1 := g36_LU t θ q₁
    rw [hacc]
    linarith
  · have hpq : q₂ ≤ 1 - T.roundAccept ψ := by
      have : ε₂ ^ 2 ≤ distTo ψ C ^ 2 := pow_le_pow_left₀ hε₂0 hd 2
      calc q₂ = α₂ * ε₂ ^ 2 := rfl
        _ ≤ α₂ * distTo ψ C ^ 2 := mul_le_mul_of_nonneg_left this hα₂.le
        _ ≤ 1 - T.roundAccept ψ := hlo
    have hanti := g36_L_anti t htpos θ q₂ (1 - T.roundAccept ψ) hq20 hpq (by linarith)
    rw [hacc]
    linarith
