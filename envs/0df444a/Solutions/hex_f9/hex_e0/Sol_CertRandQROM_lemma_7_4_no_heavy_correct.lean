-- Prove2me | solution 1 for CertRandQROM.lemma_7_4_no_heavy_correct
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:32:21.890353+00:00
-- url     : https://prove2.me/submissions/275f8141-d536-43e0-93a8-396cc036e8e6

import Mathlib
import Definitions.hex_84.hex_25.Def_CertRandQROM_code
import Definitions.hex_7d.hex_63.Def_ErasureQTanner_noisyProb
import Definitions.hex_98.hex_49.Def_CertRandQROM_biasP
import Definitions.hex_cc.hex_84.Def_CertRandQROM_Event2
import Definitions.hex_46.hex_2c.Def_TFNPRom_IsListRecoverable
import Theorems.hex_7f.hex_ab.Thm_CertRandQROM_lemma_4_3_reprogramming
import Theorems.hex_5d.hex_0c.Thm_CertRandQROM_claim_7_5_few_heavy_codewords

open CertRandQROM
open Filter

private lemma nPar_eq' (F : ℕ → Type) [∀ l, Fintype (F l)] (l : ℕ)
    (hF : Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l)) :
    nPar F l = 2 ^ Nat.log 2 l - 1 := by
  unfold nPar NPar mPar
  rw [hF]
  have key : ∀ x : ℕ, 1 ≤ x → (x * x - 1) / (x + 1) = x - 1 := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    have e2 : (y + 1) * (y + 1) = y * (y + 1 + 1) + 1 := by ring
    rw [e2, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
    omega
  have e : 2 ^ (2 * Nat.log 2 l) = 2 ^ Nat.log 2 l * 2 ^ Nat.log 2 l := by
    rw [← pow_add]
    ring_nf
  rw [e]
  exact key _ Nat.one_le_two_pow


private lemma weight_flip' {U : Type} [Fintype U] [DecidableEq U] (p : ℝ) (hp1 : p < 1)
    (h : U → Bool) (X : Finset U) (hX : ∀ u ∈ X, h u = false) :
    ErasureQTanner.noisyWeight p (flipOn h X) =
      ErasureQTanner.noisyWeight p h * (p / (1 - p)) ^ X.card := by
  simp only [ErasureQTanner.noisyWeight]
  rw [← Finset.prod_mul_prod_compl X, ← Finset.prod_mul_prod_compl X
    (fun u => if h u then p else 1 - p)]
  have h1 : ∏ u ∈ X, (if flipOn h X u then p else 1 - p) = p ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const]
    intro u hu
    simp [flipOn, hu, hX u hu]
  have h2 : ∏ u ∈ X, (if h u then p else 1 - p) = (1 - p) ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const]
    intro u hu
    simp [hX u hu]
  have h3 : ∏ u ∈ Xᶜ, (if flipOn h X u then p else 1 - p) =
      ∏ u ∈ Xᶜ, (if h u then p else 1 - p) := by
    apply Finset.prod_congr rfl
    intro u hu
    rw [Finset.mem_compl] at hu
    simp [flipOn, hu]
  rw [h1, h2, h3, div_pow]
  have : (1 - p) ^ X.card ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp

private lemma flipOn_inj' {U : Type} [DecidableEq U] (h : U → Bool) :
    Function.Injective (flipOn h) := by
  intro X Y hXY
  ext u
  have := congrFun hXY u
  by_cases hX : u ∈ X <;> by_cases hY : u ∈ Y <;> simp_all [flipOn]

private lemma biasP_bounds' (n : ℕ) (hn : 1 ≤ n) : 0 < biasP n ∧ biasP n < 1 := by
  unfold biasP
  constructor
  · positivity
  · apply pow_lt_one₀ (by norm_num) (by norm_num)
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have : 0 < Real.logb 2 (40 * Real.sqrt n) := Real.logb_pos (by norm_num) (by linarith)
    exact (Nat.ceil_pos.2 this).ne'

set_option maxHeartbeats 1000000 in
/-- **Lemma 7.4** (Coladangelo et al., arXiv:2608.31112 (sha256 b75095a2…), p.41): for every
constant `c ∈ (0, 1/2)` and `t ∈ ℕ`, with `δ(λ) = λ^{−t}`, any `α(λ) ≥ δ(λ) 2^{−⌈λ^c/3⌉}` and any
`Q(λ) = 2^{o(λ^c)}`: for sufficiently large `λ`, for every quantum query algorithm `A` making at
most `Q` queries, with probability at least `1 − L (1 − p)^{4n/5}` over the `p`-biased oracle
`H` (`p` the bias of §6.2), `H` satisfies Event2 with `s = ⌈n/10⌉`: every correct `x`
(`x ∈ C`, `H(x) = 0`) has a set `I ⊆ [n]`, `|I| = ⌈n/10⌉`, with `w̃_{i,x_i}(H) < α/(4n)` on `I`.
Written as the bad-set bound `Pr_H[¬ Event2] ≤ L (1 − p)^{4n/5}`.

**Formalization Note** Probabilities over `H` are the published `ErasureQTanner.noisyProb p` (the `p`-biased product law, `true` = value `1` with probability `p`). `L` is any function for which `C_λ` is
`(1 − 1/(5√n), ⌈2^{λ^c}⌉, L(λ))`-list recoverable for large `λ` (the paper's `L` is Lemma 5.2's,
which is such a function). The threshold `λ₀` is chosen before the algorithm. `(1 − p)^{4n/5}` is
a real power. -/
theorem solution (F : ℕ → Type) [∀ l, Field (F l)] [∀ l, Fintype (F l)]
    [∀ l, DecidableEq (F l)] (hF : ∀ l, 2 ≤ l → Fintype.card (F l) = 2 ^ (2 * Nat.log 2 l))
    (γ : ∀ l, F l) (hγ : ∀ l, 2 ≤ l → orderOf (γ l) = Fintype.card (F l) - 1)
    (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1 / 2) (t : ℕ) (α : ℕ → ℝ)
    (hα : ∀ l : ℕ, ((l : ℝ) ^ t)⁻¹ * ((2 : ℝ) ^ ⌈(l : ℝ) ^ c / 3⌉₊)⁻¹ ≤ α l)
    (Q : ℕ → ℕ) (hQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, (Q l : ℝ) ≤ (2 : ℝ) ^ (ε * (l : ℝ) ^ c))
    (L : ℕ → ℕ) (hL : ∃ l₁ : ℕ, ∀ l ≥ l₁, TFNPRom.IsListRecoverable (code F γ l)
      (1 - 1 / (5 * Real.sqrt (nPar F l))) ⌈(2 : ℝ) ^ ((l : ℝ) ^ c)⌉₊ (L l)) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (W : Type) [Fintype W] [DecidableEq W] (O : Type) [Fintype O]
      (Qa : ℕ), Qa ≤ Q l → ∀ A : QueryAlg (Dom F l) W O Qa,
        ErasureQTanner.noisyProb (biasP (nPar F l))
            (fun h => ¬ Event2 (code F γ l) A (α l) ⌈(nPar F l : ℝ) / 10⌉₊ h) ≤
          (L l : ℝ) * (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5)  := by
  classical
  -- Claim 7.5 for `Q' = max Q 1`
  have hQ'1 : ∀ l, 1 ≤ max (Q l) 1 := fun l => le_max_right _ _
  have hQ'ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop,
      ((max (Q l) 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * (l : ℝ) ^ c) := by
    intro ε hε
    filter_upwards [hQ ε hε] with l hl
    push_cast
    apply max_le hl
    apply Real.one_le_rpow (by norm_num)
    have : 0 ≤ (l : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) c
    positivity
  obtain ⟨l₀, hl₀⟩ := claim_7_5_few_heavy_codewords F hF γ hγ c hc₀ hc₁ t α hα
    (fun l => max (Q l) 1) hQ'1 hQ'ev L hL
  refine ⟨max l₀ 128, ?_⟩
  intro l hl W _ _ O _ Qa hQa A
  have hll₀ : l₀ ≤ l := le_trans (le_max_left _ _) hl
  have hl128 : 128 ≤ l := le_trans (le_max_right _ _) hl
  -- the parameters
  have hnval := nPar_eq' F l (hF l (by omega))
  have hlog7 : 7 ≤ Nat.log 2 l := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    norm_num
    omega
  have hn127 : 127 ≤ nPar F l := by
    rw [hnval]
    have : 128 ≤ 2 ^ Nat.log 2 l :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlog7)
    omega
  have hnR : (127 : ℝ) ≤ nPar F l := by exact_mod_cast hn127
  obtain ⟨hp0, hp1⟩ := biasP_bounds' (nPar F l) (by omega)
  have hαpos : 0 < α l := lt_of_lt_of_le (by positivity) (hα l)
  have hβpos : 0 < α l / (4 * (nPar F l : ℝ)) := by positivity
  have hw0 : ∀ h : Dom F l → Bool, 0 ≤ ErasureQTanner.noisyWeight (biasP (nPar F l)) h := by
    intro h
    apply Finset.prod_nonneg
    intro u _
    split_ifs <;> linarith
  have hw1 : ∑ h : Dom F l → Bool, ErasureQTanner.noisyWeight (biasP (nPar F l)) h = 1 := by
    simp only [ErasureQTanner.noisyWeight]
    rw [← Fintype.prod_sum (fun (_ : Dom F l) (b : Bool) =>
      if b then biasP (nPar F l) else 1 - biasP (nPar F l))]
    simp
  have hRHS : 0 ≤ (L l : ℝ) * (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) := by
    have : 0 ≤ 1 - biasP (nPar F l) := by linarith
    positivity
  -- the size facts
  have hs : (⌈(nPar F l : ℝ) / 10⌉₊ : ℝ) ≤ (nPar F l : ℝ) / 10 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  set k := ⌈Real.sqrt (nPar F l) / 5⌉₊ with hk
  have hsqrt : Real.sqrt (nPar F l) * Real.sqrt (nPar F l) = nPar F l :=
    Real.mul_self_sqrt (by positivity)
  have hsqrt11 : (11 : ℝ) ≤ Real.sqrt (nPar F l) := by
    rw [show (11 : ℝ) = Real.sqrt 121 by
      rw [show (121 : ℝ) = 11 * 11 by norm_num, Real.sqrt_mul_self (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hkR : (k : ℝ) ≤ Real.sqrt (nPar F l) / 5 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hC2 : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast (show k.choose 2 ≤ k ^ 2 by rw [sq]; exact this)
  have hsC : (⌈(nPar F l : ℝ) / 10⌉₊ : ℝ) + (k.choose 2 : ℝ) ≤ (nPar F l : ℝ) / 5 + 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hk2 : (k : ℝ) ^ 2 ≤ (Real.sqrt (nPar F l) / 5 + 1) ^ 2 := by gcongr
    nlinarith [hsqrt, hsqrt11]
  have hsCnat : ⌈(nPar F l : ℝ) / 10⌉₊ + k.choose 2 ≤ nPar F l := by
    have : ((⌈(nPar F l : ℝ) / 10⌉₊ + k.choose 2 : ℕ) : ℝ) ≤ (nPar F l : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  -- the case of no queries
  rcases Nat.eq_zero_or_pos Qa with hQa0 | hQapos
  · subst hQa0
    have hall : ∀ h, Event2 (code F γ l) A (α l) ⌈(nPar F l : ℝ) / 10⌉₊ h := by
      intro h x _
      obtain ⟨I, -, hIcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (nPar F l))))
        (show ⌈(nPar F l : ℝ) / 10⌉₊ ≤ (Finset.univ : Finset (Fin (nPar F l))).card by
          rw [Finset.card_univ, Fintype.card_fin]
          omega)
      refine ⟨I, hIcard, fun i _ => ?_⟩
      have : totalQueryNorm A h (i, x i) = 0 := by
        unfold totalQueryNorm
        simp
      rw [this]
      exact hβpos
    unfold ErasureQTanner.noisyProb ErasureQTanner.noisyExp
    simp only [hall, not_true_eq_false, if_false, mul_zero, Finset.sum_const_zero]
    exact hRHS
  have hQl1 : 1 ≤ Q l := le_trans hQapos hQa
  have hQ'eq : max (Q l) 1 = Q l := max_eq_left hQl1
  -- the bad oracles
  set S := Finset.univ.filter
    (fun h : Dom F l → Bool => ¬ Event2 (code F γ l) A (α l) ⌈(nPar F l : ℝ) / 10⌉₊ h) with hS
  have hgoal : ErasureQTanner.noisyProb (biasP (nPar F l))
      (fun h => ¬ Event2 (code F γ l) A (α l) ⌈(nPar F l : ℝ) / 10⌉₊ h) =
      ∑ h ∈ S, ErasureQTanner.noisyWeight (biasP (nPar F l)) h := by
    unfold ErasureQTanner.noisyProb ErasureQTanner.noisyExp
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hE : Event2 (code F γ l) A (α l) ⌈(nPar F l : ℝ) / 10⌉₊ h <;> simp [hE]
  rw [hgoal]
  have hbad : ∀ h ∈ S, ∃ x : Fin (nPar F l) → Alph F l, IsCorrect (code F γ l) h x ∧
      nPar F l - ⌈(nPar F l : ℝ) / 10⌉₊ + 1 ≤ (Finset.univ.filter
        (fun i => α l / (4 * (nPar F l : ℝ)) ≤ totalQueryNorm A h (i, x i))).card := by
    intro h hh
    rw [hS, Finset.mem_filter] at hh
    have hh2 := hh.2
    unfold Event2 at hh2
    push_neg at hh2
    obtain ⟨x, hxc, hx⟩ := hh2
    refine ⟨x, hxc, ?_⟩
    by_contra hlt
    push_neg at hlt
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (nPar F l))))
      (fun i => α l / (4 * (nPar F l : ℝ)) ≤ totalQueryNorm A h (i, x i))
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hJ : ⌈(nPar F l : ℝ) / 10⌉₊ ≤ (Finset.univ.filter
        (fun i => ¬ α l / (4 * (nPar F l : ℝ)) ≤ totalQueryNorm A h (i, x i))).card := by
      omega
    obtain ⟨I, hIJ, hIcard⟩ := Finset.exists_subset_card_eq hJ
    obtain ⟨i, hi, hβi⟩ := hx I hIcard
    have := (Finset.mem_filter.1 (hIJ hi)).2
    exact this hβi
  choose! xh hxhc hxhI using hbad
  have hinj : ∀ h, Function.Injective (fun i : Fin (nPar F l) => (i, xh h i)) := by
    intro h i j hij
    simpa using congrArg Prod.fst hij
  set Ih : (Dom F l → Bool) → Finset (Fin (nPar F l)) := fun h => Finset.univ.filter
    (fun i => α l / (4 * (nPar F l : ℝ)) ≤ totalQueryNorm A h (i, xh h i)) with hIh
  set M : (Dom F l → Bool) → Finset (Dom F l) :=
    fun h => (Ih h).image (fun i => (i, xh h i)) with hM
  have hIhdef : ∀ h, Ih h = Finset.univ.filter
      (fun i => α l / (4 * (nPar F l : ℝ)) ≤ totalQueryNorm A h (i, xh h i)) := fun h => rfl
  have hMdef : ∀ h, M h = (Ih h).image (fun i => (i, xh h i)) := fun h => rfl
  have hMcard : ∀ h, (M h).card = (Ih h).card :=
    fun h => by rw [hMdef]; exact Finset.card_image_of_injective _ (hinj h)
  have hMle : ∀ h, (M h).card ≤ nPar F l := by
    intro h
    rw [hMcard]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have h43 : ∀ h ∈ S, ∃ Ak : Finset (Dom F l), Ak ⊆ M h ∧ Ak.card ≤ k.choose 2 ∧
      ∀ X : Finset (Dom F l), X ⊆ M h \ Ak →
        k ≤ ((M h).filter fun u => α l / (4 * (nPar F l : ℝ)) / (8 * (Qa : ℝ) *
          ((M h).card : ℝ)) ^ 2 ≤ totalQueryNorm A (flipOn h X) u).card := by
    intro h hh
    have hMc : 1 + k.choose 2 ≤ (M h).card := by
      rw [hMcard, hIhdef]
      have := hxhI h hh
      omega
    exact lemma_4_3_reprogramming A (M h) (Finset.card_pos.1 (by omega)) h
      (α l / (4 * (nPar F l : ℝ))) hβpos
      (fun u hu => by
        rw [hMdef] at hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
        rw [hIhdef] at hi
        exact (Finset.mem_filter.1 hi).2) k hMc
  choose! Ak hAkM hAkcard hAk using h43
  -- the reprogrammed families
  set T : (Dom F l → Bool) → Finset (Dom F l → Bool) :=
    fun h => (M h \ Ak h).powerset.image (flipOn h) with hT
  have hcor : ∀ h ∈ S, ∀ i, h (i, xh h i) = false := fun h hh => (hxhc h hh).2
  -- each oracle lies in at most `L` families
  have hcountL : ∀ h' : Dom F l → Bool, (S.filter (fun h => h' ∈ T h)).card ≤ L l := by
    intro h'
    have h75 := hl₀ l hll₀ W O Qa (by rw [hQ'eq]; exact hQa) A h'
    refine le_trans ?_ h75
    apply Finset.card_le_card_of_injOn xh
    · intro h hh
      rw [Finset.coe_filter] at hh
      obtain ⟨hhS, hhT⟩ := hh
      obtain ⟨X, hX, hXh'⟩ := Finset.mem_image.1 hhT
      rw [Finset.mem_powerset] at hX
      have hkX := hAk h hhS X hX
      set θ := α l / (4 * (nPar F l : ℝ)) / (8 * (Qa : ℝ) * ((M h).card : ℝ)) ^ 2 with hθ
      rw [Finset.coe_filter]
      refine ⟨(hxhc h hhS).1, ?_⟩
      refine ⟨(Ih h).filter (fun i => θ ≤ totalQueryNorm A (flipOn h X) (i, xh h i)), ?_, ?_⟩
      · have hcardeq : ((Ih h).filter (fun i => θ ≤ totalQueryNorm A (flipOn h X) (i, xh h i))).card =
            ((M h).filter fun u => θ ≤ totalQueryNorm A (flipOn h X) u).card := by
          rw [hMdef h, Finset.filter_image, Finset.card_image_of_injective _ (hinj h)]
        rw [hcardeq]
        calc Real.sqrt (nPar F l) / 5 ≤ (k : ℝ) := Nat.le_ceil _
          _ ≤ _ := by exact_mod_cast hkX
      · intro i hi
        have hthr := (Finset.mem_filter.1 hi).2
        rw [← hXh']
        refine le_trans ?_ hthr
        rw [hθ]
        -- the thresholds
        have hm1 : (1 : ℝ) ≤ (M h).card := by
          have := hxhI h hhS
          have : 1 ≤ (M h).card := by rw [hMcard, hIhdef]; omega
          exact_mod_cast this
        have hmn : ((M h).card : ℝ) ≤ nPar F l := by exact_mod_cast hMle h
        have hQaR : (1 : ℝ) ≤ Qa := by exact_mod_cast hQapos
        have hQaQ : (Qa : ℝ) ≤ Q l := by exact_mod_cast hQa
        rw [hQ'eq, div_div]
        have hpos8 : 0 < 8 * (Qa : ℝ) * ((M h).card : ℝ) := by
          have : (0 : ℝ) < 8 * (Qa : ℝ) := by linarith
          exact mul_pos this (by linarith)
        apply div_le_div_of_nonneg_left hαpos.le (mul_pos (by positivity) (pow_pos hpos8 2))
        calc 4 * (nPar F l : ℝ) * (8 * (Qa : ℝ) * ((M h).card : ℝ)) ^ 2
            ≤ 4 * (nPar F l : ℝ) * (8 * (Q l : ℝ) * (nPar F l : ℝ)) ^ 2 := by gcongr
          _ = 256 * (Q l : ℝ) ^ 2 * (nPar F l : ℝ) ^ 3 := by ring
    · intro h1 hh1 h2 hh2 hx
      rw [Finset.coe_filter] at hh1 hh2
      obtain ⟨hh1S, hh1T⟩ := hh1
      obtain ⟨hh2S, hh2T⟩ := hh2
      obtain ⟨X1, hX1, e1⟩ := Finset.mem_image.1 hh1T
      obtain ⟨X2, hX2, e2⟩ := Finset.mem_image.1 hh2T
      rw [Finset.mem_powerset] at hX1 hX2
      have hreset : ∀ h ∈ S, ∀ X, X ⊆ M h \ Ak h →
          (fun u => if u ∈ Finset.univ.image (fun i => (i, xh h i)) then false
            else flipOn h X u) = h := by
        intro h hh X hX
        funext u
        by_cases hu : u ∈ Finset.univ.image (fun i => (i, xh h i))
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
          simp [hu, hcor h hh i]
        · have hu' : u ∉ X := by
            intro hX'
            apply hu
            have := Finset.sdiff_subset (hX hX')
            rw [hMdef] at this
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 this
            exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
          simp [hu, flipOn, hu']
      have r1 := hreset h1 hh1S X1 hX1
      have r2 := hreset h2 hh2S X2 hX2
      rw [e1] at r1
      rw [e2] at r2
      rw [hx] at r1
      exact r1.symm.trans r2
  -- weights of the families
  have hsumT : ∀ h ∈ S, ∑ h' ∈ T h, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' =
      ErasureQTanner.noisyWeight (biasP (nPar F l)) h *
        ((1 - biasP (nPar F l))⁻¹) ^ (M h \ Ak h).card := by
    intro h hh
    rw [hT, Finset.sum_image (fun X _ Y _ hXY => flipOn_inj' h hXY)]
    rw [Finset.sum_congr rfl (fun X hX => weight_flip' (biasP (nPar F l)) hp1 h X
      (fun u hu => by
        have hu' := Finset.sdiff_subset ((Finset.mem_powerset.1 hX) hu)
        rw [hMdef] at hu'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu'
        exact hcor h hh i))]
    have hgeom : ∑ X ∈ (M h \ Ak h).powerset,
        (biasP (nPar F l) / (1 - biasP (nPar F l))) ^ X.card =
        ((1 - biasP (nPar F l))⁻¹) ^ (M h \ Ak h).card := by
      have := Finset.sum_pow_mul_eq_add_pow (biasP (nPar F l) / (1 - biasP (nPar F l))) 1
        (M h \ Ak h)
      simp only [one_pow, mul_one] at this
      rw [this]
      have hq : 1 - biasP (nPar F l) ≠ 0 := by linarith
      have e : biasP (nPar F l) / (1 - biasP (nPar F l)) + 1 = (1 - biasP (nPar F l))⁻¹ := by
        field_simp <;> ring
      rw [e]
    rw [← Finset.mul_sum, hgeom]
  have hM'card : ∀ h ∈ S, 4 * (nPar F l : ℝ) / 5 ≤ ((M h \ Ak h).card : ℝ) := by
    intro h hh
    rw [Finset.card_sdiff_of_subset (hAkM h hh)]
    have h1 := hxhI h hh
    have h2 := hAkcard h hh
    have h3 : nPar F l - ⌈(nPar F l : ℝ) / 10⌉₊ + 1 - k.choose 2 ≤ (M h).card - (Ak h).card := by
      rw [hMcard, hIhdef]
      omega
    have h4 : ((nPar F l - ⌈(nPar F l : ℝ) / 10⌉₊ + 1 - k.choose 2 : ℕ) : ℝ) =
        (nPar F l : ℝ) - ⌈(nPar F l : ℝ) / 10⌉₊ + 1 - k.choose 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    have h5 : (((M h).card - (Ak h).card : ℕ) : ℝ) ≥
        ((nPar F l - ⌈(nPar F l : ℝ) / 10⌉₊ + 1 - k.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [h4] at h5
    linarith
  have key : ∀ h ∈ S, ErasureQTanner.noisyWeight (biasP (nPar F l)) h ≤
      (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
        ∑ h' ∈ T h, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' := by
    intro h hh
    rw [hsumT h hh]
    have hq0 : 0 < 1 - biasP (nPar F l) := by linarith
    have hq1 : 1 - biasP (nPar F l) ≤ 1 := by linarith
    have hpow : (1 - biasP (nPar F l)) ^ (M h \ Ak h).card ≤
        (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (hM'card h hh)
    have hpos : 0 < (1 - biasP (nPar F l)) ^ (M h \ Ak h).card := pow_pos hq0 _
    have hone : 1 ≤ (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
        ((1 - biasP (nPar F l))⁻¹) ^ (M h \ Ak h).card := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact hpow
    calc ErasureQTanner.noisyWeight (biasP (nPar F l)) h =
          ErasureQTanner.noisyWeight (biasP (nPar F l)) h * 1 := by ring
      _ ≤ ErasureQTanner.noisyWeight (biasP (nPar F l)) h *
          ((1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
            ((1 - biasP (nPar F l))⁻¹) ^ (M h \ Ak h).card) :=
          mul_le_mul_of_nonneg_left hone (hw0 h)
      _ = _ := by ring
  have hswap : ∑ h ∈ S, ∑ h' ∈ T h, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' =
      ∑ h' : Dom F l → Bool, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' *
        ((S.filter (fun h => h' ∈ T h)).card : ℝ) := by
    simp_rw [← Finset.sum_ite_mem_eq (T _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h' _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  calc ∑ h ∈ S, ErasureQTanner.noisyWeight (biasP (nPar F l)) h
      ≤ ∑ h ∈ S, (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
          ∑ h' ∈ T h, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' :=
        Finset.sum_le_sum key
    _ = (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
          ∑ h' : Dom F l → Bool, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' *
            ((S.filter (fun h => h' ∈ T h)).card : ℝ) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) *
          ∑ h' : Dom F l → Bool, ErasureQTanner.noisyWeight (biasP (nPar F l)) h' * (L l : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by
          have : 0 ≤ 1 - biasP (nPar F l) := by linarith
          positivity)
        apply Finset.sum_le_sum
        intro h' _
        apply mul_le_mul_of_nonneg_left _ (hw0 h')
        exact_mod_cast hcountL h'
    _ = (L l : ℝ) * (1 - biasP (nPar F l)) ^ (4 * (nPar F l : ℝ) / 5) := by
        rw [← Finset.sum_mul, hw1]
        ring
