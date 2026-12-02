-- Prove2me | solution 1 for LefebvreVariations.sums_differences_lemm_witness
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T15:00:52.159853+00:00
-- url     : https://prove2.me/submissions/78684df8-4a6a-4752-a7ad-a920c8cfce14

import Mathlib

set_option autoImplicit false

section LemmWitnessHelpers

/-! ## 1. Base-20 linear encoding of integer vectors -/

private def encode {N : ℕ} (v : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, v i * (20 : ℤ) ^ (i : ℕ)

private lemma encode_add {N : ℕ} (u v : Fin N → ℤ) :
    encode (fun i => u i + v i) = encode u + encode v := by
  simp only [encode, add_mul, Finset.sum_add_distrib]

private lemma encode_sub {N : ℕ} (u v : Fin N → ℤ) :
    encode (fun i => u i - v i) = encode u - encode v := by
  simp only [encode, sub_mul, Finset.sum_sub_distrib]

private lemma encode_injOn (N : ℕ) :
    Set.InjOn (encode (N := N)) {v : Fin N → ℤ | ∀ i, -9 ≤ v i ∧ v i ≤ 9} := by
  induction N with
  | zero =>
    intro u _ v _ _
    ext i
    exact Fin.elim0 i
  | succ N ih =>
    intro u hu v hv heq
    have hu' : ∀ i : Fin N.succ, -9 ≤ u i ∧ u i ≤ 9 := hu
    have hv' : ∀ i : Fin N.succ, -9 ≤ v i ∧ v i ≤ 9 := hv
    have heq' :
        u 0 + 20 * ∑ i : Fin N, u i.succ * (20 : ℤ) ^ (i : ℕ) =
        v 0 + 20 * ∑ i : Fin N, v i.succ * (20 : ℤ) ^ (i : ℕ) := by
      simpa [encode, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_assoc, mul_left_comm] using heq
    have h20 : (20 : ℤ) ∣ u 0 - v 0 := by
      refine ⟨∑ i : Fin N, v i.succ * (20 : ℤ) ^ (i : ℕ) -
          ∑ i : Fin N, u i.succ * (20 : ℤ) ^ (i : ℕ), ?_⟩
      linarith
    obtain ⟨q, hq⟩ := h20
    have hbd1 : -18 ≤ u 0 - v 0 := by linarith [(hu' 0).1, (hv' 0).2]
    have hbd2 : u 0 - v 0 ≤ 18 := by linarith [(hu' 0).2, (hv' 0).1]
    have hq0 : q = 0 := by omega
    have h0 : u 0 = v 0 := by omega
    have htail_eq : encode (fun i : Fin N => u i.succ) = encode (fun i : Fin N => v i.succ) := by
      dsimp [encode]
      linarith
    have htail := ih (fun i => hu' i.succ) (fun i => hv' i.succ) htail_eq
    ext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

/-! ## 2. Multinomial type classes on arbitrary finite types -/

private def typeClass (α : Type*) [Fintype α] [DecidableEq α] {k : ℕ} (c : Fin k → ℕ) :
    Finset (α → Fin k) :=
  Finset.univ.filter fun w => ∀ j, (Finset.univ.filter fun i => w i = j).card = c j

private lemma mem_typeClass_iff {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {c : Fin k → ℕ} {w : α → Fin k} :
    w ∈ typeClass α c ↔ ∀ j, (Finset.univ.filter fun i => w i = j).card = c j := by
  simp [typeClass]

private lemma card_typeClass_mul :
    ∀ (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (c : Fin k → ℕ),
      (∑ j, c j) = Fintype.card α →
      (typeClass α c).card * (∏ j, (c j).factorial) = (Fintype.card α).factorial := by
  intro k
  induction k with
  | zero =>
    intro α _ _ c hsum
    have hcard0 : Fintype.card α = 0 := by simpa using hsum.symm
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard0
    have huniv : typeClass α c = {fun a => IsEmpty.elim hempty a} := by
      ext w
      simp [typeClass, funext_iff]
    rw [huniv]
    simp
  | succ k ih =>
    intro α _ _ c hsum
    let c' : Fin k → ℕ := fun j => c j.succ
    have hsum' : c 0 + ∑ j : Fin k, c' j = Fintype.card α := by
      simpa [Fin.sum_univ_succ, c'] using hsum
    have hle : c 0 ≤ Fintype.card α := by omega
    let S := Finset.powersetCard (c 0) (Finset.univ : Finset α)
    have hpart : typeClass α c = S.biUnion fun A =>
        (typeClass {i : α // i ∉ A} c').image fun w' i =>
          if hi : i ∈ A then 0 else (w' ⟨i, hi⟩).succ := by
      ext w
      simp only [mem_typeClass_iff, Finset.mem_biUnion, Finset.mem_image, S, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · intro hw
        let A : Finset α := Finset.univ.filter (fun i => w i = 0)
        refine ⟨A, hw 0, fun ⟨i, hi⟩ => (w i).pred fun h0 =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩), ?_, ?_⟩
        · intro j
          have hcard_eq :
              (Finset.univ.filter (fun x : {i : α // i ∉ A} =>
                (w x.1).pred (fun h0 => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)) = j)).card =
              (Finset.univ.filter fun i : α => w i = j.succ).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro ⟨i, hi⟩ hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rw [← Fin.succ_inj, Fin.succ_pred] at hx; exact hx
            · intro x _ y _ hxy
              exact Subtype.ext hxy
            · intro i hi
              have hwi : w i = j.succ := (Finset.mem_filter.mp hi).2
              have hiA : i ∉ A := fun hm => by
                have hw0 : w i = 0 := (Finset.mem_filter.mp hm).2
                exact Fin.succ_ne_zero j (hwi.symm.trans hw0)
              refine ⟨⟨i, hiA⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← Fin.succ_inj, Fin.succ_pred]; exact hwi
          simpa [c', hcard_eq] using hw j.succ
        · funext i
          dsimp
          split_ifs with hi
          · exact ((Finset.mem_filter.mp hi).2).symm
          · exact Fin.succ_pred _ _
      · rintro ⟨A, hA, w', hw', rfl⟩ j
        refine Fin.cases ?_ ?_ j
        · have hfil : Finset.univ.filter (fun i => (if hi : i ∈ A then (0 : Fin (k + 1)) else (w' ⟨i, hi⟩).succ) = 0) = A := by
            ext i; by_cases hi : i ∈ A <;> simp [hi]
          rw [hfil, hA]
        · intro j'
          have hcard_eq :
              (Finset.univ.filter fun i =>
                (if hi : i ∈ A then (0 : Fin (k + 1)) else (w' ⟨i, hi⟩).succ) = j'.succ).card =
              (Finset.univ.filter fun x : {i : α // i ∉ A} => w' x = j').card := by
            refine Finset.card_bij (fun i hi =>
              ⟨i, fun hiA => by
                have h0 := (Finset.mem_filter.mp hi).2
                simp only [hiA, ↓reduceDIte] at h0
                exact absurd h0.symm (Fin.succ_ne_zero j')⟩) ?_ ?_ ?_
            · intro i hi
              have h0 := (Finset.mem_filter.mp hi).2
              by_cases hiA : i ∈ A
              · simp only [hiA, ↓reduceDIte] at h0
                exact absurd h0.symm (Fin.succ_ne_zero j')
              · simp only [hiA, ↓reduceDIte, Fin.succ_inj] at h0
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            · intro i₁ _ i₂ _ h
              exact congrArg Subtype.val h
            · intro ⟨i, hiA⟩ hx
              refine ⟨i, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              simp [hiA, hx]
          rw [hcard_eq]
          exact hw' j'
    have hcard_eq : (typeClass α c).card =
        ∑ A ∈ S, (typeClass {i : α // i ∉ A} c').card := by
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => ?_
        apply Finset.card_image_of_injOn
        intro w₁ _ w₂ _ heq
        funext ⟨i, hi⟩
        have h1 := congrFun heq i
        simp only [hi, ↓reduceDIte, Fin.succ_inj] at h1
        exact h1
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Finset.mem_image] at hw1 hw2
        rcases hw1 with ⟨w₁, _, rfl⟩
        rcases hw2 with ⟨w₂, _, hw₂⟩
        apply hne
        ext i
        have hi_eq := congrFun hw₂ i
        by_cases h1 : i ∈ A₁ <;> by_cases h2 : i ∈ A₂ <;> simp [h1, h2] at hi_eq ⊢
        · exact absurd hi_eq.symm (Fin.succ_ne_zero _)
    have hconst : ∀ A ∈ S,
        (typeClass {i : α // i ∉ A} c').card * (∏ j : Fin k, (c' j).factorial) =
          (Fintype.card α - c 0).factorial := by
      intro A hA
      have hcardA : A.card = c 0 := (Finset.mem_powersetCard.mp hA).2
      have hcard_sub : Fintype.card {i : α // i ∉ A} = Fintype.card α - c 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcardA]
      rw [← hcard_sub]
      apply ih {i : α // i ∉ A} c'
      rw [hcard_sub]
      omega
    calc
      (typeClass α c).card * (∏ j : Fin (k + 1), (c j).factorial)
          = (∑ A ∈ S, (typeClass {i : α // i ∉ A} c').card * (∏ j : Fin k, (c' j).factorial)) *
              (c 0).factorial := by
            rw [hcard_eq, Fin.prod_univ_succ, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ => ?_
            dsimp [c']; ring
      _ = (∑ _A ∈ S, (Fintype.card α - c 0).factorial) * (c 0).factorial := by
            congr 1
            exact Finset.sum_congr rfl hconst
      _ = (Fintype.card α).choose (c 0) * (Fintype.card α - c 0).factorial * (c 0).factorial := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
      _ = (Fintype.card α).choose (c 0) * (c 0).factorial * (Fintype.card α - c 0).factorial := by
            ring
      _ = (Fintype.card α).factorial := Nat.choose_mul_factorial_mul_factorial hle

private lemma card_typeClass_pos {N k : ℕ} {c : Fin k → ℕ} (hsum : (∑ j, c j) = N) :
    0 < (typeClass (Fin N) c).card := by
  have hm := card_typeClass_mul k (Fin N) c (by simpa [Fintype.card_fin] using hsum)
  rw [Fintype.card_fin] at hm
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm; exact (Nat.factorial_pos N).ne' hm.symm

private lemma log_card_typeClass {N k : ℕ} {c : Fin k → ℕ} (hsum : (∑ j, c j) = N) :
    Real.log ((typeClass (Fin N) c).card : ℝ) =
      Real.log (N.factorial : ℝ) - ∑ j, Real.log ((c j).factorial : ℝ) := by
  have hm := card_typeClass_mul k (Fin N) c (by simpa [Fintype.card_fin] using hsum)
  rw [Fintype.card_fin] at hm
  have hcast : ((typeClass (Fin N) c).card : ℝ) * (∏ j : Fin k, ((c j).factorial : ℝ)) =
      (N.factorial : ℝ) := by
    exact_mod_cast hm
  have hc_pos : (0 : ℝ) < (typeClass (Fin N) c).card := Nat.cast_pos.mpr (card_typeClass_pos hsum)
  have hp_pos : (0 : ℝ) < ∏ j : Fin k, ((c j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlog : Real.log (((typeClass (Fin N) c).card : ℝ) * (∏ j : Fin k, ((c j).factorial : ℝ))) =
      Real.log (N.factorial : ℝ) := congrArg Real.log hcast
  rw [Real.log_mul hc_pos.ne' hp_pos.ne',
    Real.log_prod (fun j _ => (Nat.cast_pos.mpr (Nat.factorial_pos (c j))).ne')] at hlog
  linarith

private lemma typeClass_comp {N k r : ℕ} {c : Fin k → ℕ} (φ : Fin k → Fin r)
    (c' : Fin r → ℕ) (hc' : ∀ a, c' a = ∑ j ∈ Finset.univ.filter (fun j => φ j = a), c j)
    {w : Fin N → Fin k} (hw : w ∈ typeClass (Fin N) c) :
    φ ∘ w ∈ typeClass (Fin N) c' := by
  rw [mem_typeClass_iff] at hw ⊢
  intro a
  have hpart : Finset.univ.filter (fun i => φ (w i) = a) =
      (Finset.univ.filter (fun j => φ j = a)).biUnion fun j =>
        Finset.univ.filter (fun i => w i = j) := by
    ext i
    simp
  dsimp only [Function.comp_apply]
  rw [hpart, Finset.card_biUnion]
  · rw [hc' a]
    exact Finset.sum_congr rfl fun j _ => hw j
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hne (hi1.symm.trans hi2)

/-! ## 3. Lemm's 7-point construction (`M = 4056`) -/

private def xCoord : Fin 7 → ℤ := ![0, 1, 1, 2, 2, 3, 3]
private def yCoord : Fin 7 → ℤ := ![1, 1, 0, 0, -1, -1, -2]

private def xVal : Fin 4 → ℤ := ![0, 1, 2, 3]
private def yVal : Fin 4 → ℤ := ![1, 0, -1, -2]
private def sVal : Fin 2 → ℤ := ![1, 2]

private def fx : Fin 7 → Fin 4 := ![0, 1, 1, 2, 2, 3, 3]
private def fy : Fin 7 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3]
private def fs : Fin 7 → Fin 2 := ![0, 1, 0, 1, 0, 1, 0]

private def ks : Fin 7 → ℕ := ![1, 114, 911, 2004, 911, 114, 1]
private def ksx : Fin 4 → ℕ := ![1, 1025, 2915, 115]
private def ksy : Fin 4 → ℕ := ![115, 2915, 1025, 1]
private def kss : Fin 2 → ℕ := ![1824, 2232]

private lemma ks_sum : ∑ j : Fin 7, ks j = 4056 := by decide
private lemma ksx_sum : ∑ j : Fin 4, ksx j = 4056 := by decide
private lemma ksy_sum : ∑ j : Fin 4, ksy j = 4056 := by decide
private lemma kss_sum : ∑ j : Fin 2, kss j = 4056 := by decide

private lemma xCoord_eq : ∀ j, xCoord j = xVal (fx j) := by decide
private lemma yCoord_eq : ∀ j, yCoord j = yVal (fy j) := by decide
private lemma sCoord_eq : ∀ j, xCoord j + yCoord j = sVal (fs j) := by decide

private lemma diff_inj : Function.Injective (fun j : Fin 7 => xCoord j - yCoord j) := by
  decide

private lemma diff_bd : ∀ j : Fin 7, -9 ≤ xCoord j - yCoord j ∧ xCoord j - yCoord j ≤ 9 := by
  decide

private lemma fx_fiber : ∀ a : Fin 4, ksx a = ∑ j ∈ Finset.univ.filter (fun j => fx j = a), ks j := by
  decide

private lemma fy_fiber : ∀ a : Fin 4, ksy a = ∑ j ∈ Finset.univ.filter (fun j => fy j = a), ks j := by
  decide

private lemma fs_fiber : ∀ a : Fin 2, kss a = ∑ j ∈ Finset.univ.filter (fun j => fs j = a), ks j := by
  decide

private lemma card_typeClass_ksy_eq_ksx (m : ℕ) :
    (typeClass (Fin (m * 4056)) (fun a => m * ksy a)).card =
      (typeClass (Fin (m * 4056)) (fun a => m * ksx a)).card := by
  have hm_x : (∑ a : Fin 4, m * ksx a) = m * 4056 := by
    rw [← Finset.mul_sum, ksx_sum]
  have hm_y : (∑ a : Fin 4, m * ksy a) = m * 4056 := by
    rw [← Finset.mul_sum, ksy_sum]
  have hx := card_typeClass_mul 4 (Fin (m * 4056)) (fun a => m * ksx a)
    (by simpa [Fintype.card_fin] using hm_x)
  have hy := card_typeClass_mul 4 (Fin (m * 4056)) (fun a => m * ksy a)
    (by simpa [Fintype.card_fin] using hm_y)
  have hprod : (∏ a : Fin 4, (m * ksy a).factorial) = ∏ a : Fin 4, (m * ksx a).factorial := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have hx0 : ksx 0 = 1 := rfl
    have hx1 : ksx 1 = 1025 := rfl
    have hx2 : ksx 2 = 2915 := rfl
    have hx3 : ksx 3 = 115 := rfl
    have hy0 : ksy 0 = 115 := rfl
    have hy1 : ksy 1 = 2915 := rfl
    have hy2 : ksy 2 = 1025 := rfl
    have hy3 : ksy 3 = 1 := rfl
    rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
    ring
  rw [hprod] at hy
  have hpos : 0 < ∏ a : Fin 4, (m * ksx a).factorial :=
    Finset.prod_pos fun a _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hpos (hy.trans hx.symm)

/-! ## 4. Elementary Stirling bounds for `log (n!)` -/

private lemma log_factorial_lower : ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (n.factorial : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hlog_step : Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hk_pos.ne'] at hlog_step
      have hmul : (k : ℝ) * (Real.log (k + 1 : ℝ) - Real.log k) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
        have h2 : (k : ℝ) * ((k + 1 : ℝ) / k - 1) = 1 := by
          field_simp [hk_pos.ne']
          ring
        linarith
      push_cast
      linarith

private lemma log_factorial_upper : ∀ n : ℕ, 1 ≤ n →
    Real.log (n.factorial : ℝ) ≤ (n + 1 : ℝ) * Real.log (n + 1 : ℝ) - n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      have hhalf : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [one_div, Real.log_inv] at hhalf
      norm_num
      linarith
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpos1 : (0 : ℝ) < k + 1 := by positivity
      have hpos2 : (0 : ℝ) < k + 2 := by positivity
      have hlog_step : Real.log ((k + 1 : ℝ) / (k + 2 : ℝ)) ≤ (k + 1 : ℝ) / (k + 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog_step
      have hmul : (k + 2 : ℝ) * (Real.log (k + 1 : ℝ) - Real.log (k + 2 : ℝ)) ≤ -1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog_step hpos2.le
        have h2 : (k + 2 : ℝ) * ((k + 1 : ℝ) / (k + 2 : ℝ) - 1) = -1 := by
          field_simp [hpos2.ne']
          ring
        linarith
      push_cast
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      linarith

private lemma log_succ_mul_le {c N : ℕ} (hc : 1 ≤ c) (hcN : c ≤ N) :
    (c + 1 : ℝ) * Real.log (c + 1 : ℝ) ≤ (c : ℝ) * Real.log c + 1 + Real.log (N + 1 : ℝ) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hlog : Real.log ((c + 1 : ℝ) / c) ≤ (c + 1 : ℝ) / c - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc_pos.ne'] at hlog
  have h1 : (c : ℝ) * (Real.log (c + 1 : ℝ) - Real.log c) ≤ 1 := by
    have ha := mul_le_mul_of_nonneg_left hlog hc_pos.le
    have hb : (c : ℝ) * ((c + 1 : ℝ) / c - 1) = 1 := by
      field_simp [hc_pos.ne']
      ring
    linarith
  have h2 : Real.log (c + 1 : ℝ) ≤ Real.log (N + 1 : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hcN)
  linarith

/-! ## 5. Rigorous rational Taylor bounds for `Real.log` -/

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) := by
  let S : ℝ → ℝ := fun x => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)
  let L : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x))
  have hL_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt L (2 / (1 - x ^ 2)) x := fun x hx => by
    have hx1 : x < 1 := hx.2.trans_lt ht1
    have hx_neg : -1 < x := by linarith [hx.1]
    have h1x : 0 < 1 + x := by linarith
    have hmx : 0 < 1 - x := by linarith
    have hden_d : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).const_sub 1)
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div hden_d hmx.ne'
    have hcomp := (Real.hasDerivAt_log (div_pos h1x hmx).ne').comp x hq
    refine hcomp.congr_deriv ?_
    field_simp [h1x.ne', hmx.ne', (by nlinarith [hx1, hx_neg] : 1 - x ^ 2 ≠ 0)]
    ring
  have hS_deriv : ∀ x : ℝ, HasDerivAt S (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x :=
      ((hasDerivAt_pow 3 x).div_const 3)
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (5 * x ^ 4 / 5) x :=
      ((hasDerivAt_pow 5 x).div_const 5)
    have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (7 * x ^ 6 / 7) x :=
      ((hasDerivAt_pow 7 x).div_const 7)
    exact (((((h1.add h3).add h5).add h7).const_mul 2)).congr_deriv (by ring)
  have h_diff_lo : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ L x - S x := by
    have hmono : MonotoneOn (fun x => L x - S x) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact ContinuousOn.sub (fun x hx => (hL_deriv x hx).continuousAt.continuousWithinAt)
          (fun x _ => (hS_deriv x).continuousAt.continuousWithinAt)
      · exact fun x hx =>
          ((hL_deriv x (interior_subset hx)).fun_sub (hS_deriv x)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        have hd := (hL_deriv x hxi).fun_sub (hS_deriv x)
        rw [hd.deriv]
        have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hxi.1, hxi.2.trans_lt ht1]
        have heq : 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) =
            2 * x ^ 8 / (1 - x ^ 2) := by
          field_simp [hx1.ne']
          ring
        rw [heq]
        positivity
    intro x hx
    have h0 := hmono (Set.left_mem_Icc.mpr ht0) hx hx.1
    have hLS0 : L 0 - S 0 = 0 := by simp [L, S]
    linarith
  have h_lo := h_diff_lo t (Set.right_mem_Icc.mpr ht0)
  let U : ℝ → ℝ := fun x => S x + 2 * x ^ 9 / (9 * (1 - t ^ 2))
  have hU_deriv : ∀ x : ℝ, HasDerivAt U
      (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) + 2 * x ^ 8 / (1 - t ^ 2)) x := fun x => by
    have h9 : HasDerivAt (fun y : ℝ => 2 * y ^ 9 / (9 * (1 - t ^ 2)))
        (2 * (9 * x ^ 8) / (9 * (1 - t ^ 2))) x :=
      ((hasDerivAt_pow 9 x).const_mul 2).div_const _
    refine ((hS_deriv x).add h9).congr_deriv ?_
    have ht_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
    field_simp [ht_ne]
  have h_diff_hi : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ U x - L x := by
    have hmono : MonotoneOn (fun x => U x - L x) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact ContinuousOn.sub (fun x _ => (hU_deriv x).continuousAt.continuousWithinAt)
          (fun x hx => (hL_deriv x hx).continuousAt.continuousWithinAt)
      · exact fun x hx =>
          ((hU_deriv x).fun_sub (hL_deriv x (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        have hd := (hU_deriv x).fun_sub (hL_deriv x hxi)
        rw [hd.deriv]
        have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hxi.1, hxi.2.trans_lt ht1]
        have ht_pos : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
        have heq : 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) + 2 * x ^ 8 / (1 - t ^ 2) -
            2 / (1 - x ^ 2) =
            2 * x ^ 8 * (t ^ 2 - x ^ 2) / ((1 - t ^ 2) * (1 - x ^ 2)) := by
          field_simp [hx1.ne', ht_pos.ne']
          ring
        rw [heq]
        have htx : 0 ≤ t ^ 2 - x ^ 2 := by nlinarith [hxi.1, hxi.2]
        positivity
    intro x hx
    have h0 := hmono (Set.left_mem_Icc.mpr ht0) hx hx.1
    have hUL0 : U 0 - L 0 = 0 := by simp [U, S, L]
    linarith
  have h_hi := h_diff_hi t (Set.right_mem_Icc.mpr ht0)
  have h_id : 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) =
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by ring
  refine ⟨by dsimp [L, S] at h_lo; linarith, ?_⟩
  dsimp [U, S, L] at h_hi
  linarith [h_hi, h_id]

private lemma log_ratio_bounds_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -(2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2)))) ≤
        Real.log ((1 - t) / (1 + t)) ∧
    Real.log ((1 - t) / (1 + t)) ≤ -(2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)) := by
  have h := log_ratio_bounds ht0 ht1
  have hinv : Real.log ((1 - t) / (1 + t)) = -Real.log ((1 + t) / (1 - t)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp [(by linarith : 1 + t ≠ 0), (by linarith : 1 - t ≠ 0)]
  rw [hinv]
  constructor <;> linarith

private lemma log_two_bounds :
    (6931471804 : ℝ) / 10 ^ 10 ≤ Real.log 2 ∧ Real.log 2 ≤ (6931471807 : ℝ) / 10 ^ 10 := by
  have h1 := log_ratio_bounds (t := 1 / 17) (by norm_num) (by norm_num)
  have h2 := log_ratio_bounds (t := 6487 / 124585) (by norm_num) (by norm_num)
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h65 : (1 + (6487 / 124585 : ℝ)) / (1 - 6487 / 124585) = 65536 / 59049 := by norm_num
  rw [h98] at h1
  rw [h65] at h2
  norm_num at h1 h2
  have hlog2 : Real.log 2 = 5 * Real.log (9 / 8) + Real.log (65536 / 59049) := by
    have hpow : (2 : ℝ) = (9 / 8 : ℝ) ^ 5 * (65536 / 59049 : ℝ) := by norm_num
    conv_lhs => rw [hpow]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  rw [hlog2]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma log_three_bounds :
    (10986122885 : ℝ) / 10 ^ 10 ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122890 : ℝ) / 10 ^ 10 := by
  have h2 := log_two_bounds
  have h1 := log_ratio_bounds (t := 1 / 17) (by norm_num) (by norm_num)
  have h2' := log_ratio_bounds (t := 13 / 499) (by norm_num) (by norm_num)
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h256 : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [h98] at h1
  rw [h256] at h2'
  norm_num at h1 h2'
  have hlog3 : Real.log 3 = Real.log 2 + 3 * Real.log (9 / 8) + Real.log (256 / 243) := by
    have hpow : (3 : ℝ) = 2 * (9 / 8 : ℝ) ^ 3 * (256 / 243 : ℝ) := by norm_num
    conv_lhs => rw [hpow]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  rw [hlog3]
  constructor <;> linarith [h2.1, h2.2, h1.1, h1.2, h2'.1, h2'.2]

private lemma log_five_bounds :
    (16094379120 : ℝ) / 10 ^ 10 ≤ Real.log 5 ∧ Real.log 5 ≤ (16094379129 : ℝ) / 10 ^ 10 := by
  have h2 := log_two_bounds
  have h1 := log_ratio_bounds (t := 1 / 17) (by norm_num) (by norm_num)
  have h2' := log_ratio_bounds_neg (t := 1 / 161) (by norm_num) (by norm_num)
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h80 : (1 - (1 / 161 : ℝ)) / (1 + 1 / 161) = 80 / 81 := by norm_num
  rw [h98] at h1
  rw [h80] at h2'
  norm_num at h1 h2'
  have hlog5 : Real.log 5 = 2 * Real.log 2 + 2 * Real.log (9 / 8) + Real.log (80 / 81) := by
    have hpow : (5 : ℝ) = (2 : ℝ) ^ 2 * (9 / 8 : ℝ) ^ 2 * (80 / 81 : ℝ) := by norm_num
    conv_lhs => rw [hpow]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    ring
  rw [hlog5]
  constructor <;> linarith [h2.1, h2.2, h1.1, h1.2, h2'.1, h2'.2]

private lemma log_approx_neg {n a k p q : ℕ} {lbase_lo lbase_hi : ℝ}
    (hsplit : (n : ℝ) = (a : ℝ) * (2 : ℝ) ^ k * ((1 - (p : ℝ) / q) / (1 + (p : ℝ) / q)))
    (ha_pos : 0 < a) (hp0 : 0 ≤ (p : ℝ) / q) (hq1 : (p : ℝ) / q < 1)
    (hlb : lbase_lo ≤ Real.log (a : ℝ)) (hub : Real.log (a : ℝ) ≤ lbase_hi) :
    lbase_lo + k * ((6931471804 : ℝ) / 10 ^ 10) -
        2 * ((p : ℝ) / q + ((p : ℝ) / q) ^ 3 / 3 + ((p : ℝ) / q) ^ 5 / 5 +
          ((p : ℝ) / q) ^ 7 / 7 + ((p : ℝ) / q) ^ 9 / (9 * (1 - ((p : ℝ) / q) ^ 2))) ≤
      Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤
      lbase_hi + k * ((6931471807 : ℝ) / 10 ^ 10) -
        2 * ((p : ℝ) / q + ((p : ℝ) / q) ^ 3 / 3 + ((p : ℝ) / q) ^ 5 / 5 +
          ((p : ℝ) / q) ^ 7 / 7) := by
  have hrat := log_ratio_bounds_neg hp0 hq1
  have h2 := log_two_bounds
  have hn_eq : Real.log (n : ℝ) =
      Real.log (a : ℝ) + k * Real.log 2 + Real.log ((1 - (p : ℝ) / q) / (1 + (p : ℝ) / q)) := by
    have hpos1 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hpos2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpos3 : (1 - (p : ℝ) / q) / (1 + (p : ℝ) / q) ≠ 0 := by
      have : 0 < 1 - (p : ℝ) / q := by linarith
      have : 0 < 1 + (p : ℝ) / q := by linarith
      positivity
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (mul_ne_zero hpos1 hpos2) hpos3, Real.log_mul hpos1 hpos2, Real.log_pow]
  rw [hn_eq]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2_lo : (k : ℝ) * ((6931471804 : ℝ) / 10 ^ 10) ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.1 hk_nn
  have hk2_hi : (k : ℝ) * Real.log 2 ≤ k * ((6931471807 : ℝ) / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left h2.2 hk_nn
  constructor <;> linarith [hrat.1, hrat.2]

private lemma entropy_M_bounds :
    (4056 : ℝ) * Real.log 4056 -
        (2 * (1 : ℝ) * Real.log 1 + 2 * 114 * Real.log 114 + 2 * 911 * Real.log 911 +
          2004 * Real.log 2004) ≥ (4964.892 : ℝ) ∧
    (4056 : ℝ) * Real.log 4056 -
        (1 * Real.log 1 + 1025 * Real.log 1025 + 2915 * Real.log 2915 +
          115 * Real.log 115) ≤ (2790.853 : ℝ) ∧
    (4056 : ℝ) * Real.log 4056 -
        (1824 * Real.log 1824 + 2232 * Real.log 2232) ≤ (2790.85 : ℝ) := by
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h15_eq : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h15_lo : (27080502005 : ℝ) / 10 ^ 10 ≤ Real.log 15 := by linarith [h15_eq, h3.1, h5.1]
  have h15_hi : Real.log 15 ≤ (27080502019 : ℝ) / 10 ^ 10 := by linarith [h15_eq, h3.2, h5.2]
  have h9_eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h9_lo : (21972245770 : ℝ) / 10 ^ 10 ≤ Real.log 9 := by linarith [h9_eq, h3.1]
  have h9_hi : Real.log 9 ≤ (21972245780 : ℝ) / 10 ^ 10 := by linarith [h9_eq, h3.2]
  have l114 := log_approx_neg (n := 114) (a := 15) (k := 3) (p := 1) (q := 39)
    (lbase_lo := 27080502005 / 10 ^ 10) (lbase_hi := 27080502019 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h15_lo h15_hi
  have l115 := log_approx_neg (n := 115) (a := 15) (k := 3) (p := 1) (q := 47)
    (lbase_lo := 27080502005 / 10 ^ 10) (lbase_hi := 27080502019 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h15_lo h15_hi
  have l911 := log_approx_neg (n := 911) (a := 15) (k := 6) (p := 49) (q := 1871)
    (lbase_lo := 27080502005 / 10 ^ 10) (lbase_hi := 27080502019 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h15_lo h15_hi
  have l1824 := log_approx_neg (n := 1824) (a := 15) (k := 7) (p := 1) (q := 39)
    (lbase_lo := 27080502005 / 10 ^ 10) (lbase_hi := 27080502019 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h15_lo h15_hi
  have l2004 := log_approx_neg (n := 2004) (a := 1) (k := 11) (p := 11) (q := 1013)
    (lbase_lo := 0) (lbase_hi := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
  have l2232 := log_approx_neg (n := 2232) (a := 9) (k := 8) (p := 1) (q := 63)
    (lbase_lo := 21972245770 / 10 ^ 10) (lbase_hi := 21972245780 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h9_lo h9_hi
  have l2915 := log_approx_neg (n := 2915) (a := 3) (k := 10) (p := 157) (q := 5987)
    (lbase_lo := 10986122885 / 10 ^ 10) (lbase_hi := 10986122890 / 10 ^ 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3.1 h3.2
  have l4056 := log_approx_neg (n := 4056) (a := 1) (k := 12) (p := 5) (q := 1019)
    (lbase_lo := 0) (lbase_hi := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp)
  norm_num at l114 l115 l911 l1824 l2004 l2232 l2915 l4056
  have l1025 : (69324478800 : ℝ) / 10 ^ 10 ≤ Real.log 1025 ∧
      Real.log 1025 ≤ (69324479000 : ℝ) / 10 ^ 10 := by
    have hrat := log_ratio_bounds (t := 1 / 2049) (by norm_num) (by norm_num)
    have h1025 : (1 + (1 / 2049 : ℝ)) / (1 - (1 / 2049 : ℝ)) = 1025 / 1024 := by norm_num
    rw [h1025] at hrat
    norm_num at hrat
    have hln : Real.log 1025 = 10 * Real.log 2 + Real.log (1025 / 1024) := by
      have hsplit : (1025 : ℝ) = (2 : ℝ) ^ 10 * (1025 / 1024 : ℝ) := by norm_num
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [hln]
    constructor <;> linarith [hrat.1, hrat.2, h2.1, h2.2]
  simp only [Real.log_one, mul_zero]
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [l114.2, l115.1, l911.2, l1025.1, l1824.1, l2004.2, l2232.1, l2915.1, l4056.1, l4056.2]

private lemma witness_for_m (m : ℕ) (hm_pos : 0 < m)
    (hN_bound : ((m * 4056 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 40)
    (hgap_m : (88949 : ℝ) * ((m : ℝ) * (2790.853 : ℝ) + 41) <
      (50000 : ℝ) * ((m : ℝ) * (4964.892 : ℝ) - 567)) :
    ∃ G : Finset (ℤ × ℤ),
      (max (max (G.image Prod.fst).card (G.image Prod.snd).card)
          (G.image (fun g => g.1 + g.2)).card) ^ 88949 <
        (G.image (fun g => g.1 - g.2)).card ^ 50000 := by
  let N : ℕ := m * 4056
  have hN_pos : 0 < N := by positivity
  let c : Fin 7 → ℕ := fun j => m * ks j
  let cx : Fin 4 → ℕ := fun a => m * ksx a
  let cy : Fin 4 → ℕ := fun a => m * ksy a
  let cs : Fin 2 → ℕ := fun a => m * kss a
  have hc_sum : (∑ j : Fin 7, c j) = N := by
    simp only [c, ← Finset.mul_sum, ks_sum, N]
  have hcx_sum : (∑ a : Fin 4, cx a) = N := by
    simp only [cx, ← Finset.mul_sum, ksx_sum, N]
  have hcy_sum : (∑ a : Fin 4, cy a) = N := by
    simp only [cy, ← Finset.mul_sum, ksy_sum, N]
  have hcs_sum : (∑ a : Fin 2, cs a) = N := by
    simp only [cs, ← Finset.mul_sum, kss_sum, N]
  let T := typeClass (Fin N) c
  let G : Finset (ℤ × ℤ) := T.image (fun w => (encode (xCoord ∘ w), encode (yCoord ∘ w)))
  refine ⟨G, ?_⟩
  have h_diff_card : (G.image (fun g => g.1 - g.2)).card = T.card := by
    have heq : G.image (fun g => g.1 - g.2) =
        T.image (fun w => encode (fun i => xCoord (w i) - yCoord (w i))) := by
      ext z
      simp only [Finset.mem_image, G]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨w, hw, hw_eq⟩, rfl⟩
        have ha : a = encode (xCoord ∘ w) := (Prod.ext_iff.mp hw_eq).1.symm
        have hb : b = encode (yCoord ∘ w) := (Prod.ext_iff.mp hw_eq).2.symm
        refine ⟨w, hw, ?_⟩
        rw [ha, hb, ← encode_sub]
        rfl
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(encode (xCoord ∘ w), encode (yCoord ∘ w)), ⟨w, hw, rfl⟩, ?_⟩
        rw [← encode_sub]
        rfl
    rw [heq]
    apply Finset.card_image_of_injOn
    intro w₁ hw₁ w₂ hw₂ henc
    have hv1 : (fun i => xCoord (w₁ i) - yCoord (w₁ i)) ∈
        {v : Fin N → ℤ | ∀ i, -9 ≤ v i ∧ v i ≤ 9} := fun i => diff_bd (w₁ i)
    have hv2 : (fun i => xCoord (w₂ i) - yCoord (w₂ i)) ∈
        {v : Fin N → ℤ | ∀ i, -9 ≤ v i ∧ v i ≤ 9} := fun i => diff_bd (w₂ i)
    have hvec := encode_injOn N hv1 hv2 henc
    funext i
    exact diff_inj (congrFun hvec i)
  have h_fst_card : (G.image Prod.fst).card ≤ (typeClass (Fin N) cx).card := by
    have hsub : G.image Prod.fst ⊆
        (typeClass (Fin N) cx).image (fun u => encode (xVal ∘ u)) := by
      intro z hz
      simp only [Finset.mem_image, G] at hz
      rcases hz with ⟨⟨a, b⟩, ⟨w, hw, hw_eq⟩, rfl⟩
      have ha : a = encode (xCoord ∘ w) := (Prod.ext_iff.mp hw_eq).1.symm
      refine Finset.mem_image.mpr ⟨fx ∘ w, typeClass_comp fx cx (fun a => by simp [cx, fx_fiber, c, Finset.mul_sum]) hw, ?_⟩
      rw [ha]
      congr 1
      ext i
      exact (xCoord_eq (w i)).symm
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h_snd_card : (G.image Prod.snd).card ≤ (typeClass (Fin N) cx).card := by
    have hsub : G.image Prod.snd ⊆
        (typeClass (Fin N) cy).image (fun u => encode (yVal ∘ u)) := by
      intro z hz
      simp only [Finset.mem_image, G] at hz
      rcases hz with ⟨⟨a, b⟩, ⟨w, hw, hw_eq⟩, rfl⟩
      have hb : b = encode (yCoord ∘ w) := (Prod.ext_iff.mp hw_eq).2.symm
      refine Finset.mem_image.mpr ⟨fy ∘ w, typeClass_comp fy cy (fun a => by simp [cy, fy_fiber, c, Finset.mul_sum]) hw, ?_⟩
      rw [hb]
      congr 1
      ext i
      exact (yCoord_eq (w i)).symm
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [card_typeClass_ksy_eq_ksx m] at hle
  have h_sum_card : (G.image (fun g => g.1 + g.2)).card ≤ (typeClass (Fin N) cs).card := by
    have hsub : G.image (fun g => g.1 + g.2) ⊆
        (typeClass (Fin N) cs).image (fun u => encode (sVal ∘ u)) := by
      intro z hz
      simp only [Finset.mem_image, G] at hz
      rcases hz with ⟨⟨a, b⟩, ⟨w, hw, hw_eq⟩, rfl⟩
      have ha : a = encode (xCoord ∘ w) := (Prod.ext_iff.mp hw_eq).1.symm
      have hb : b = encode (yCoord ∘ w) := (Prod.ext_iff.mp hw_eq).2.symm
      refine Finset.mem_image.mpr ⟨fs ∘ w, typeClass_comp fs cs (fun a => by simp [cs, fs_fiber, c, Finset.mul_sum]) hw, ?_⟩
      rw [ha, hb, ← encode_add]
      congr 1
      ext i
      exact (sCoord_eq (w i)).symm
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 40 := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 40 := hN_bound
    have h1 := Real.log_le_log (by positivity) hle
    have h2 : Real.log ((2 : ℝ) ^ 40) = 40 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hT_log : (m : ℝ) * (4964.892 : ℝ) - 567 ≤ Real.log (T.card : ℝ) := by
    rw [log_card_typeClass hc_sum]
    have hc_pos : ∀ j : Fin 7, 1 ≤ c j := by
      intro j
      fin_cases j <;> (dsimp [c, ks]; omega)
    have hN_lb := log_factorial_lower N hN_pos
    have hc_ub : ∀ j : Fin 7, Real.log ((c j).factorial : ℝ) ≤
        (c j : ℝ) * Real.log (c j : ℝ) + 41 - (c j : ℝ) := fun j => by
      have h1 := log_factorial_upper (c j) (hc_pos j)
      have hcN : c j ≤ N := by
        rw [← hc_sum]
        exact Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ j)
      have h2 := log_succ_mul_le (hc_pos j) hcN
      push_cast at hlogN1 ⊢
      linarith
    have hsum_ub : ∑ j : Fin 7, Real.log ((c j).factorial : ℝ) ≤
        (∑ j : Fin 7, ((c j : ℝ) * Real.log (c j : ℝ) - (c j : ℝ))) + 287 := by
      calc
        ∑ j : Fin 7, Real.log ((c j).factorial : ℝ)
            ≤ ∑ j : Fin 7, ((c j : ℝ) * Real.log (c j : ℝ) - (c j : ℝ) + 41) :=
              Finset.sum_le_sum fun j _ => by linarith [hc_ub j]
        _ = (∑ j : Fin 7, ((c j : ℝ) * Real.log (c j : ℝ) - (c j : ℝ))) + 287 := by
              rw [Finset.sum_add_distrib]
              norm_num
    have hN_sum : ∑ j : Fin 7, (c j : ℝ) = (N : ℝ) := by exact_mod_cast hc_sum
    have hlog_expand :
        (N : ℝ) * Real.log (N : ℝ) - ∑ j : Fin 7, (c j : ℝ) * Real.log (c j : ℝ) =
        (m : ℝ) * ((4056 : ℝ) * Real.log 4056 -
          (2 * (1 : ℝ) * Real.log 1 + 2 * 114 * Real.log 114 + 2 * 911 * Real.log 911 +
            2004 * Real.log 2004)) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hN_eq : Real.log (N : ℝ) = Real.log (m : ℝ) + Real.log 4056 := by
        have : (N : ℝ) = (m : ℝ) * 4056 := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r (by norm_num)]
      have hc_eq : ∀ j : Fin 7, Real.log (c j : ℝ) = Real.log (m : ℝ) + Real.log (ks j : ℝ) := fun j => by
        have hkpos : (ks j : ℝ) ≠ 0 := by fin_cases j <;> norm_num [ks]
        have : (c j : ℝ) = (m : ℝ) * (ks j : ℝ) := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r hkpos]
      rw [Fin.sum_univ_seven, hN_eq, hc_eq, hc_eq, hc_eq, hc_eq, hc_eq, hc_eq, hc_eq]
      have h0 : ks 0 = 1 := rfl
      have h1 : ks 1 = 114 := rfl
      have h2 : ks 2 = 911 := rfl
      have h3 : ks 3 = 2004 := rfl
      have h4 : ks 4 = 911 := rfl
      have h5 : ks 5 = 114 := rfl
      have h6 : ks 6 = 1 := rfl
      simp only [N, c, h0, h1, h2, h3, h4, h5, h6]
      push_cast
      ring
    have h_ent := entropy_M_bounds.1
    have hsum_split : ∑ j : Fin 7, ((c j : ℝ) * Real.log (c j : ℝ) - (c j : ℝ)) =
        (∑ j : Fin 7, (c j : ℝ) * Real.log (c j : ℝ)) - (N : ℝ) := by
      rw [Finset.sum_sub_distrib, hN_sum]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 := mul_le_mul_of_nonneg_left h_ent hm_nn
    linarith [hN_lb, hsum_ub, hsum_split, hlog_expand, h1]
  have hX_log : Real.log ((typeClass (Fin N) cx).card : ℝ) ≤ (m : ℝ) * (2790.853 : ℝ) + 41 := by
    rw [log_card_typeClass hcx_sum]
    have hcx_pos : ∀ a : Fin 4, 1 ≤ cx a := fun a => by fin_cases a <;> (dsimp [cx, ksx]; omega)
    have hN_ub : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 41 := by
      have h1 := log_factorial_upper N hN_pos
      have h2 := log_succ_mul_le hN_pos (le_refl N)
      push_cast at hlogN1 ⊢
      linarith
    have hsum_lb : (∑ a : Fin 4, ((cx a : ℝ) * Real.log (cx a : ℝ) - (cx a : ℝ) + 1)) ≤
        ∑ a : Fin 4, Real.log ((cx a).factorial : ℝ) :=
      Finset.sum_le_sum fun a _ => log_factorial_lower (cx a) (hcx_pos a)
    have hN_sum : ∑ a : Fin 4, (cx a : ℝ) = (N : ℝ) := by exact_mod_cast hcx_sum
    have hsum_split : ∑ a : Fin 4, ((cx a : ℝ) * Real.log (cx a : ℝ) - (cx a : ℝ) + 1) =
        (∑ a : Fin 4, (cx a : ℝ) * Real.log (cx a : ℝ)) - (N : ℝ) + 4 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hN_sum]
      norm_num
    have hlog_expand :
        (N : ℝ) * Real.log (N : ℝ) - ∑ a : Fin 4, (cx a : ℝ) * Real.log (cx a : ℝ) =
        (m : ℝ) * ((4056 : ℝ) * Real.log 4056 -
          (1 * Real.log 1 + 1025 * Real.log 1025 + 2915 * Real.log 2915 + 115 * Real.log 115)) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hN_eq : Real.log (N : ℝ) = Real.log (m : ℝ) + Real.log 4056 := by
        have : (N : ℝ) = (m : ℝ) * 4056 := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r (by norm_num)]
      have hcx_eq : ∀ a : Fin 4, Real.log (cx a : ℝ) = Real.log (m : ℝ) + Real.log (ksx a : ℝ) := fun a => by
        have hkpos : (ksx a : ℝ) ≠ 0 := by fin_cases a <;> norm_num [ksx]
        have : (cx a : ℝ) = (m : ℝ) * (ksx a : ℝ) := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r hkpos]
      rw [Fin.sum_univ_four, hN_eq, hcx_eq, hcx_eq, hcx_eq, hcx_eq]
      have h0 : ksx 0 = 1 := rfl
      have h1 : ksx 1 = 1025 := rfl
      have h2 : ksx 2 = 2915 := rfl
      have h3 : ksx 3 = 115 := rfl
      simp only [N, cx, h0, h1, h2, h3]
      push_cast
      ring
    have h1 := mul_le_mul_of_nonneg_left entropy_M_bounds.2.1 (Nat.cast_nonneg m)
    linarith [hN_ub, hsum_lb, hsum_split, hlog_expand, h1]
  have hS_log : Real.log ((typeClass (Fin N) cs).card : ℝ) ≤ (m : ℝ) * (2790.85 : ℝ) + 41 := by
    rw [log_card_typeClass hcs_sum]
    have hcs_pos : ∀ a : Fin 2, 1 ≤ cs a := fun a => by fin_cases a <;> (dsimp [cs, kss]; omega)
    have hN_ub : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 41 := by
      have h1 := log_factorial_upper N hN_pos
      have h2 := log_succ_mul_le hN_pos (le_refl N)
      push_cast at hlogN1 ⊢
      linarith
    have hsum_lb : (∑ a : Fin 2, ((cs a : ℝ) * Real.log (cs a : ℝ) - (cs a : ℝ) + 1)) ≤
        ∑ a : Fin 2, Real.log ((cs a).factorial : ℝ) :=
      Finset.sum_le_sum fun a _ => log_factorial_lower (cs a) (hcs_pos a)
    have hN_sum : ∑ a : Fin 2, (cs a : ℝ) = (N : ℝ) := by exact_mod_cast hcs_sum
    have hsum_split : ∑ a : Fin 2, ((cs a : ℝ) * Real.log (cs a : ℝ) - (cs a : ℝ) + 1) =
        (∑ a : Fin 2, (cs a : ℝ) * Real.log (cs a : ℝ)) - (N : ℝ) + 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hN_sum]
      norm_num
    have hlog_expand :
        (N : ℝ) * Real.log (N : ℝ) - ∑ a : Fin 2, (cs a : ℝ) * Real.log (cs a : ℝ) =
        (m : ℝ) * ((4056 : ℝ) * Real.log 4056 - (1824 * Real.log 1824 + 2232 * Real.log 2232)) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hN_eq : Real.log (N : ℝ) = Real.log (m : ℝ) + Real.log 4056 := by
        have : (N : ℝ) = (m : ℝ) * 4056 := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r (by norm_num)]
      have hcs_eq : ∀ a : Fin 2, Real.log (cs a : ℝ) = Real.log (m : ℝ) + Real.log (kss a : ℝ) := fun a => by
        have hkpos : (kss a : ℝ) ≠ 0 := by fin_cases a <;> norm_num [kss]
        have : (cs a : ℝ) = (m : ℝ) * (kss a : ℝ) := by exact_mod_cast rfl
        rw [this, Real.log_mul hm_r hkpos]
      rw [Fin.sum_univ_two, hN_eq, hcs_eq, hcs_eq]
      have h0 : kss 0 = 1824 := rfl
      have h1 : kss 1 = 2232 := rfl
      simp only [N, cs, h0, h1]
      push_cast
      ring
    have h1 := mul_le_mul_of_nonneg_left entropy_M_bounds.2.2 (Nat.cast_nonneg m)
    linarith [hN_ub, hsum_lb, hsum_split, hlog_expand, h1]
  set M₀ := max (max (G.image Prod.fst).card (G.image Prod.snd).card)
      (G.image (fun g => g.1 + g.2)).card
  have hT_pos : 0 < T.card := card_typeClass_pos hc_sum
  have hM₀_pos : 0 < M₀ := by
    have hG_ne : G.Nonempty := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hT_pos
      exact ⟨_, Finset.mem_image_of_mem _ hw⟩
    have hfst : 0 < (G.image Prod.fst).card := (hG_ne.image Prod.fst).card_pos
    exact lt_of_lt_of_le hfst (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM₀_bd : M₀ ≤ max (typeClass (Fin N) cx).card (typeClass (Fin N) cs).card :=
    max_le (max_le (h_fst_card.trans (le_max_left _ _)) (h_snd_card.trans (le_max_left _ _))) (h_sum_card.trans (le_max_right _ _))
  have hM₀_log : Real.log (M₀ : ℝ) ≤ (m : ℝ) * (2790.853 : ℝ) + 41 := by
    rcases le_max_iff.mp hM₀_bd with hM1 | hM2
    · have hle : Real.log (M₀ : ℝ) ≤ Real.log ((typeClass (Fin N) cx).card : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hM₀_pos) (by exact_mod_cast hM1)
      linarith
    · have hle : Real.log (M₀ : ℝ) ≤ Real.log ((typeClass (Fin N) cs).card : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hM₀_pos) (by exact_mod_cast hM2)
      linarith
  have h_gap : (88949 : ℝ) * Real.log (M₀ : ℝ) < (50000 : ℝ) * Real.log ((G.image (fun g => g.1 - g.2)).card : ℝ) := by
    rw [h_diff_card]
    linarith [hM₀_log, hT_log, hgap_m]
  have h_exp : ((M₀ : ℝ) ^ (88949 : ℕ)) < (((G.image (fun g => g.1 - g.2)).card : ℝ) ^ (50000 : ℕ)) := by
    have h1 : Real.exp (Real.log ((M₀ : ℝ) ^ (88949 : ℕ))) = (M₀ : ℝ) ^ (88949 : ℕ) :=
      Real.exp_log (pow_pos (Nat.cast_pos.mpr hM₀_pos) _)
    have h2 : Real.exp (Real.log (((G.image (fun g => g.1 - g.2)).card : ℝ) ^ (50000 : ℕ))) =
        ((G.image (fun g => g.1 - g.2)).card : ℝ) ^ (50000 : ℕ) :=
      Real.exp_log (pow_pos (Nat.cast_pos.mpr (h_diff_card.symm ▸ hT_pos)) _)
    rw [← h1, ← h2]
    apply Real.exp_lt_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    exact h_gap
  exact_mod_cast h_exp

end LemmWitnessHelpers

theorem solution :
    ∃ G : Finset (ℤ × ℤ),
      (max (max (G.image Prod.fst).card (G.image Prod.snd).card)
          (G.image (fun g => g.1 + g.2)).card) ^ 88949 <
        (G.image (fun g => g.1 - g.2)).card ^ 50000 :=
  witness_for_m (10 ^ 8) (by norm_num) (by norm_num) (by norm_num)
