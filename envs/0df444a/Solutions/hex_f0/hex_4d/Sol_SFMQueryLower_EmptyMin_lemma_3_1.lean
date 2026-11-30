-- Prove2me | solution 1 for SFMQueryLower.EmptyMin.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:28.214789+00:00
-- url     : https://prove2.me/submissions/69624297-aae8-41b1-bda6-48f4514b4efd

import Definitions.hex_08.hex_ec.Def_SFMQueryLower_EmptyMin_LayerSampling

set_option autoImplicit false
open scoped ENNReal

namespace SFMQueryLower.EmptyMin
namespace SQ

open Finset

theorem B_exec_agree {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) :
    ∀ t, (∀ t' < t, ∀ S, issuedQuery B f t' = some S → f S = g S) →
      execution B f t = execution B g t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have e := ih (fun t' ht' => h t' (Nat.lt_succ_of_lt ht'))
    have ht := h t (Nat.lt_succ_self t)
    rw [execution, execution, ← e]
    unfold issuedQuery at ht
    rcases hx : execution B f t with _ | (a | hh)
    · rfl
    · rfl
    · rw [hx] at ht
      rcases hb : B hh with S | a | _
      · simp only [hb] at ht ⊢
        rw [ht S rfl]
      · simp only [hb]
      · simp only [hb]

theorem B_issue_congr {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) (t : ℕ)
    (e : execution B f t = execution B g t) : issuedQuery B f t = issuedQuery B g t := by
  unfold issuedQuery; rw [e]

def B_mod {m : ℕ} (R : Finset (Fin m)) (S : Finset (Fin m)) : Fin 3 :=
  if Disjoint S R then 1 else 0

theorem B_pass_mod {m k : ℕ} (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool)
    (X : LayerPair m k) (q : ℕ) (h : PassesWithin B X q) :
    ∃ t < q, ∃ S, issuedQuery B (B_mod X.val.2) t = some S ∧ Disjoint S X.val.2 ∧
      X.val.1 ⊆ S := by
  classical
  obtain ⟨t, htq, S, hS, h2⟩ := h
  have hex : ∃ t, ∃ S, issuedQuery B (layerOracle X) t = some S ∧ layerOracle X S = 2 :=
    ⟨t, S, hS, h2⟩
  have ht0 : Nat.find hex ≤ t := Nat.find_min' hex ⟨S, hS, h2⟩
  obtain ⟨S0, hS0, h20⟩ := Nat.find_spec hex
  have agree : ∀ t' < Nat.find hex, ∀ S', issuedQuery B (layerOracle X) t' = some S' →
      layerOracle X S' = B_mod X.val.2 S' := by
    intro t' ht' S' hS'
    have hn := Nat.find_min hex ht'
    have hne : layerOracle X S' ≠ 2 := fun h => hn ⟨S', hS', h⟩
    unfold layerOracle B_mod at *
    by_cases h1 : Disjoint S' X.val.2
    · by_cases h2 : X.val.1 ⊆ S'
      · simp [h1, h2] at hne
      · simp [h1, h2]
    · simp [h1]
  have e := B_exec_agree B _ _ (Nat.find hex) agree
  have hiq : issuedQuery B (B_mod X.val.2) (Nat.find hex) = some S0 := by
    rw [← hS0]; exact (B_issue_congr B _ _ _ e).symm
  refine ⟨Nat.find hex, lt_of_le_of_lt ht0 htq, S0, hiq, ?_⟩
  unfold layerOracle at h20
  by_cases h1 : Disjoint S0 X.val.2
  · by_cases h2 : X.val.1 ⊆ S0
    · exact ⟨h1, h2⟩
    · simp [h1, h2] at h20
  · simp [h1] at h20

def B_next {m : ℕ} (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool)
    (e : Option (Sum Bool (List (Finset (Fin m) × Fin 3)))) (r : Fin 3) :
    Option (Sum Bool (List (Finset (Fin m) × Fin 3))) :=
  match e with
  | none => none
  | some (.inl a) => some (.inl a)
  | some (.inr h) =>
    match B h with
    | .query S => some (.inr (h ++ [(S, r)]))
    | .answer a => some (.inl a)
    | .diverge => none

theorem B_exec_succ {m : ℕ} (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool)
    (R : Finset (Fin m)) (t : ℕ) :
    ∃ r ∈ ({0, 1} : Finset (Fin 3)),
      execution B (B_mod R) (t + 1) = B_next B (execution B (B_mod R) t) r := by
  rw [execution]
  rcases hx : execution B (B_mod R) t with _ | (a | hh)
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨0, by simp, rfl⟩
  · rcases hb : B hh with S | a | _
    · refine ⟨B_mod R S, ?_, ?_⟩
      · unfold B_mod; split_ifs <;> simp
      · simp only [B_next, hb]
    · exact ⟨0, by simp, by simp only [B_next, hb]⟩
    · exact ⟨0, by simp, by simp only [B_next, hb]⟩

theorem B_img_exec {m : ℕ} (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool) (t : ℕ) :
    ((univ : Finset (Finset (Fin m))).image (fun R => execution B (B_mod R) t)).card ≤ 2 ^ t := by
  classical
  induction t with
  | zero =>
    have : (univ : Finset (Finset (Fin m))).image (fun R => execution B (B_mod R) 0) ⊆
        {some (.inr [])} := by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨R, _, rfl⟩ := hx
      simp [execution]
    simpa using card_le_card this
  | succ t ih =>
    have hsub : (univ : Finset (Finset (Fin m))).image (fun R => execution B (B_mod R) (t + 1)) ⊆
        (((univ : Finset (Finset (Fin m))).image (fun R => execution B (B_mod R) t)) ×ˢ
          ({0, 1} : Finset (Fin 3))).image (fun p => B_next B p.1 p.2) := by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨R, _, rfl⟩ := hx
      obtain ⟨r, hr, he⟩ := B_exec_succ B R t
      rw [he]
      exact mem_image.2 ⟨(execution B (B_mod R) t, r), mem_product.2
        ⟨mem_image.2 ⟨R, mem_univ _, rfl⟩, hr⟩, rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ 2 ^ t * 2 := by
        apply Nat.mul_le_mul ih
        exact (card_le_two)
      _ = 2 ^ (t + 1) := by ring

theorem B_img_issue {m : ℕ} (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool) (t : ℕ) :
    ((univ : Finset (Finset (Fin m))).image (fun R => issuedQuery B (B_mod R) t)).card ≤ 2 ^ t := by
  classical
  let G : Option (Sum Bool (List (Finset (Fin m) × Fin 3))) → Option (Finset (Fin m)) :=
    fun e => match e with
    | some (.inr h) =>
      match B h with
      | .query S => some S
      | _ => none
    | _ => none
  have : (univ : Finset (Finset (Fin m))).image (fun R => issuedQuery B (B_mod R) t) =
      ((univ : Finset (Finset (Fin m))).image (fun R => execution B (B_mod R) t)).image G := by
    rw [image_image]
    apply image_congr
    intro R _
    simp only [Function.comp]
    unfold issuedQuery
    rcases hx : execution B (B_mod R) t with _ | (a | h)
    · simp [G]
    · simp [G]
    · rcases hb : B h with S | a | _ <;> simp [G, hb]
  rw [this]
  exact card_image_le.trans (B_img_exec B t)

theorem B_sum_layer {m k : ℕ} (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    ∑ X : LayerPair m k, g X.val =
      ∑ R ∈ powersetCard k (univ : Finset (Fin m)),
        ∑ P ∈ powersetCard k (univ \ R), g (P, R) := by
  classical
  have h1 : ∑ X : LayerPair m k, g X.val =
      ∑ x ∈ (univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun X => Disjoint X.1 X.2 ∧ X.1.card = k ∧ X.2.card = k), g x :=
    (Finset.sum_subtype (p := fun X : Finset (Fin m) × Finset (Fin m) =>
      Disjoint X.1 X.2 ∧ X.1.card = k ∧ X.2.card = k) (F := instFintypeLayerPair m k) _
      (by simp) g).symm
  rw [h1]
  apply Finset.sum_finset_product_right
  intro p
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, Finset.subset_sdiff]
  tauto

theorem B_desc (a b k : ℕ) (h : a ≤ b) :
    a.descFactorial k * b ^ k ≤ b.descFactorial k * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (a - k) * b ≤ (b - k) * a := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm a b]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
    calc (a - k) * a.descFactorial k * (b ^ k * b)
        = ((a - k) * b) * (a.descFactorial k * b ^ k) := by ring
      _ ≤ ((b - k) * a) * (b.descFactorial k * a ^ k) := Nat.mul_le_mul h2 ih
      _ = _ := by ring

theorem B_choose_ratio (a b k : ℕ) (h : a ≤ b) :
    a.choose k * b ^ k ≤ b.choose k * a ^ k := by
  have := B_desc a b k h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at this
  exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos k)


theorem B_choose_real (a b k : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (a.choose k : ℝ) ≤ (b.choose k : ℝ) * ((a : ℝ) / b) ^ k := by
  have := B_choose_ratio a b k h
  have h' : (a.choose k : ℝ) * (b : ℝ) ^ k ≤ (b.choose k : ℝ) * (a : ℝ) ^ k := by
    exact_mod_cast this
  have hbk : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hbk]
  exact h'

theorem B_real1 (a b c m s : ℝ) (ha : a ≤ b - c + s ^ 2) (hb : b ≤ m) (hc : m ≤ s * c)
    (hm : s ^ 4 ≤ m) (hs : 2 ≤ s) (hb0 : 0 < b) : a / b ≤ 1 - 1 / (2 * s) := by
  have hs0 : 0 < s := by linarith
  have h3 : s ^ 3 ≤ c := by
    have : s * s ^ 3 ≤ s * c := by nlinarith
    exact le_of_mul_le_mul_left this hs0
  have h4 : 2 * s ^ 2 ≤ c := by nlinarith
  rw [div_le_iff₀ hb0]
  have : 2 * s * a ≤ (2 * s - 1) * b := by nlinarith
  have h2s : 0 < 2 * s := by linarith
  rw [show (1 - 1 / (2 * s)) * b = (2 * s - 1) * b / (2 * s) by field_simp]
  rw [le_div_iff₀ h2s]
  linarith

theorem B_pow_exp (s : ℝ) (k : ℕ) (hs : 2 ≤ s) (hk : (k : ℝ) = s ^ 2) :
    (1 - 1 / (2 * s)) ^ k ≤ Real.exp (-(s / 2)) := by
  have hs0 : 0 < s := by linarith
  have h1 : 1 - 1 / (2 * s) ≤ Real.exp (-(1 / (2 * s))) := by
    have := Real.add_one_le_exp (-(1 / (2 * s)))
    linarith
  have h0 : 0 ≤ 1 - 1 / (2 * s) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  calc (1 - 1 / (2 * s)) ^ k ≤ (Real.exp (-(1 / (2 * s)))) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = Real.exp (k * (-(1 / (2 * s)))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-(s / 2)) := by
      congr 1; rw [hk]; field_simp

theorem B_N {m k : ℕ} (hk : k ≤ m) :
    ∑ X : LayerPair m k, (1 : ℝ) = (m.choose k : ℝ) * ((m - k).choose k : ℝ) := by
  classical
  rw [B_sum_layer (fun _ => (1 : ℝ))]
  have : ∀ R ∈ powersetCard k (univ : Finset (Fin m)),
      ∑ P ∈ powersetCard k (univ \ R), (1 : ℝ) = ((m - k).choose k : ℝ) := by
    intro R hR
    rw [mem_powersetCard] at hR
    rw [sum_const, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, hR.2]
    simp
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin]
  simp

theorem B_E1_R {m k : ℕ} (hk : 16 ≤ k) (hm : k ^ 2 ≤ m) (R S : Finset (Fin m)) (hR : R.card = k)
    (hbig : (m : ℝ) ≤ Real.sqrt k * (univ \ S).card) :
    (((powersetCard k (univ \ R)).filter (fun P => P ⊆ S)).card : ℝ) ≤
      ((m - k).choose k : ℝ) * Real.exp (-(Real.sqrt k / 2)) := by
  classical
  set s := Real.sqrt (k : ℝ) with hs_def
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hss : s ^ 2 = k := Real.sq_sqrt hk0
  have hs4 : (4 : ℝ) ≤ s := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  set T := (univ : Finset (Fin m)) \ R
  have hT : T.card = m - k := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hR]
  have hkm : k ≤ m := le_trans (by nlinarith) hm
  have hb0 : 0 < m - k := by
    have : k < k ^ 2 := by nlinarith
    omega
  have hsub : (powersetCard k T).filter (fun P => P ⊆ S) ⊆ powersetCard k (T ∩ S) := by
    intro P hP
    rw [mem_filter, mem_powersetCard] at hP
    rw [mem_powersetCard]
    exact ⟨subset_inter hP.1.1 hP.2, hP.1.2⟩
  have h1 := card_le_card hsub
  rw [card_powersetCard] at h1
  have hab : (T ∩ S).card ≤ m - k := hT ▸ card_le_card inter_subset_left
  have h2 := B_choose_real (T ∩ S).card (m - k) k hab hb0
  -- counting facts
  have hia := card_inter_add_card_sdiff T S
  have hc : (univ \ S).card ≤ (T \ S).card + k := by
    have : univ \ S ⊆ (T \ S) ∪ R := by
      intro x hx
      by_cases hxR : x ∈ R
      · exact mem_union_right _ hxR
      · apply mem_union_left
        simp only [mem_sdiff, mem_univ, true_and] at hx ⊢
        exact ⟨by simp [T, hxR], hx⟩
    calc _ ≤ _ := card_le_card this
      _ ≤ _ := card_union_le _ _
      _ = _ := by rw [hR]
  have hratio : ((T ∩ S).card : ℝ) / ((m - k : ℕ) : ℝ) ≤ 1 - 1 / (2 * s) := by
    apply B_real1 _ _ ((univ \ S).card : ℝ) (m : ℝ) s
    · have e1 : ((T ∩ S).card : ℝ) + (T \ S).card = (m - k : ℕ) := by
        rw [← hT]; exact_mod_cast hia
      have e2 : ((univ \ S).card : ℝ) ≤ (T \ S).card + k := by exact_mod_cast hc
      rw [hss]; linarith
    · exact_mod_cast Nat.sub_le m k
    · exact hbig
    · have : s ^ 4 = (k : ℝ) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hss]
      rw [this]; exact_mod_cast hm
    · linarith
    · exact_mod_cast hb0
  have h0 : (0 : ℝ) ≤ ((T ∩ S).card : ℝ) / ((m - k : ℕ) : ℝ) := by positivity
  have h3 := B_pow_exp s k (by linarith) hss.symm
  have h4 : (((T ∩ S).card : ℝ) / ((m - k : ℕ) : ℝ)) ^ k ≤ Real.exp (-(s / 2)) :=
    (pow_le_pow_left₀ h0 hratio k).trans h3
  calc (((powersetCard k T).filter (fun P => P ⊆ S)).card : ℝ) ≤ ((T ∩ S).card.choose k : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left h4 (by positivity)

theorem B_E2_S {m k : ℕ} (hk : 16 ≤ k) (hm : k ^ 2 ≤ m) (S : Finset (Fin m))
    (hsmall : ¬ (m : ℝ) ≤ Real.sqrt k * (univ \ S).card) :
    (((powersetCard k (univ : Finset (Fin m))).filter (fun R => Disjoint S R)).card : ℝ) ≤
      (m.choose k : ℝ) * (1 / Real.sqrt k) ^ k := by
  classical
  set s := Real.sqrt (k : ℝ) with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  have hsub : (powersetCard k (univ : Finset (Fin m))).filter (fun R => Disjoint S R) ⊆
      powersetCard k (univ \ S) := by
    intro R hR
    rw [mem_filter, mem_powersetCard] at hR
    rw [mem_powersetCard, Finset.subset_sdiff]
    exact ⟨⟨subset_univ _, hR.2.symm⟩, hR.1.2⟩
  have h1 := card_le_card hsub
  rw [card_powersetCard] at h1
  have hm0 : 0 < m := by nlinarith
  have hc : (univ \ S).card ≤ m := by
    calc _ ≤ (univ : Finset (Fin m)).card := card_le_card sdiff_subset
      _ = m := by simp
  have h2 := B_choose_real (univ \ S).card m k hc hm0
  have hratio : (((univ \ S).card : ℝ) / (m : ℝ)) ≤ 1 / s := by
    push Not at hsmall
    rw [div_le_div_iff₀ (by exact_mod_cast hm0) hs0]
    linarith
  have h0 : (0 : ℝ) ≤ ((univ \ S).card : ℝ) / (m : ℝ) := by positivity
  calc _ ≤ (((univ \ S).card).choose k : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hratio k) (by positivity)

theorem B_geom (q : ℕ) : ∑ t ∈ range q, 2 ^ t < 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, pow_succ]; omega


open Classical in
theorem B_count {m k : ℕ} (hk : 16 ≤ k) (hm : k ^ 2 ≤ m) (q : ℕ)
    (B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool) :
    (∑ X : LayerPair m k, if PassesWithin B X q then (1 : ℝ) else 0) ≤
      (∑ X : LayerPair m k, (1 : ℝ)) *
        (q * Real.exp (-(Real.sqrt k / 2)) + 2 ^ q * (1 / Real.sqrt k) ^ k) := by
  classical
  set s := Real.sqrt (k : ℝ) with hs_def
  have hkm : k ≤ m := le_trans (by nlinarith) hm
  set N := ∑ X : LayerPair m k, (1 : ℝ) with hN
  have hNval : N = (m.choose k : ℝ) * ((m - k).choose k : ℝ) := B_N hkm
  let big : Finset (Fin m) → Prop := fun S => (m : ℝ) ≤ s * (univ \ S).card
  let E1 : ℕ → LayerPair m k → Prop := fun t X =>
    ∃ S, issuedQuery B (B_mod X.val.2) t = some S ∧ X.val.1 ⊆ S ∧ big S
  let SS : Finset (Finset (Fin m)) := univ.filter (fun S =>
    (∃ t < q, ∃ R, issuedQuery B (B_mod R) t = some S) ∧ ¬ big S)
  -- pointwise bound
  have hpt : ∀ X : LayerPair m k, (if PassesWithin B X q then (1 : ℝ) else 0) ≤
      ∑ t ∈ range q, (if E1 t X then (1 : ℝ) else 0) +
        ∑ S ∈ SS, (if Disjoint S X.val.2 then (1 : ℝ) else 0) := by
    intro X
    split_ifs with hp
    · obtain ⟨t, htq, S, hS, hd, hP⟩ := B_pass_mod B X q hp
      by_cases hb : big S
      · have h1 : (1 : ℝ) ≤ ∑ t ∈ range q, (if E1 t X then (1 : ℝ) else 0) := by
          refine le_trans ?_ (Finset.single_le_sum (f := fun t => if E1 t X then (1 : ℝ) else 0)
            (fun _ _ => by positivity) (mem_range.2 htq))
          show (1 : ℝ) ≤ if E1 t X then 1 else 0
          rw [if_pos ⟨S, hS, hP, hb⟩]
        have h2 : (0 : ℝ) ≤ ∑ S ∈ SS, (if Disjoint S X.val.2 then (1 : ℝ) else 0) := by positivity
        linarith
      · have hSS : S ∈ SS := by
          simp only [SS, mem_filter, mem_univ, true_and]
          exact ⟨⟨t, htq, X.val.2, hS⟩, hb⟩
        have h1 : (1 : ℝ) ≤ ∑ S ∈ SS, (if Disjoint S X.val.2 then (1 : ℝ) else 0) := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun S => if Disjoint S X.val.2 then (1 : ℝ) else 0)
            (fun _ _ => by positivity) hSS)
          show (1 : ℝ) ≤ if Disjoint S X.val.2 then 1 else 0
          rw [if_pos hd]
        have h2 : (0 : ℝ) ≤ ∑ t ∈ range q, (if E1 t X then (1 : ℝ) else 0) := by positivity
        linarith
    · positivity
  -- E1 bound
  have hE1 : ∀ t, ∑ X : LayerPair m k, (if E1 t X then (1 : ℝ) else 0) ≤
      N * Real.exp (-(s / 2)) := by
    intro t
    have := B_sum_layer (k := k) (fun PR : Finset (Fin m) × Finset (Fin m) =>
      if (∃ S, issuedQuery B (B_mod PR.2) t = some S ∧ PR.1 ⊆ S ∧ big S) then (1 : ℝ) else 0)
    simp only at this
    rw [show (∑ X : LayerPair m k, (if E1 t X then (1 : ℝ) else 0)) =
      ∑ X : LayerPair m k, (if (∃ S, issuedQuery B (B_mod X.val.2) t = some S ∧ X.val.1 ⊆ S ∧
        big S) then (1 : ℝ) else 0) from rfl, this]
    have hR : ∀ R ∈ powersetCard k (univ : Finset (Fin m)),
        ∑ P ∈ powersetCard k (univ \ R),
          (if (∃ S, issuedQuery B (B_mod R) t = some S ∧ P ⊆ S ∧ big S) then (1 : ℝ) else 0) ≤
        ((m - k).choose k : ℝ) * Real.exp (-(s / 2)) := by
      intro R hRm
      rw [mem_powersetCard] at hRm
      by_cases hE : ∃ S, issuedQuery B (B_mod R) t = some S ∧ big S
      · obtain ⟨S, hS, hb⟩ := hE
        have : ∀ P ∈ powersetCard k (univ \ R),
            (if (∃ S, issuedQuery B (B_mod R) t = some S ∧ P ⊆ S ∧ big S) then (1 : ℝ) else 0) =
            (if P ⊆ S then (1 : ℝ) else 0) := by
          intro P _
          congr 1
          apply propext
          constructor
          · rintro ⟨S', hS', hP, _⟩
            rw [hS] at hS'; cases hS'; exact hP
          · intro hP; exact ⟨S, hS, hP, hb⟩
        rw [sum_congr rfl this, sum_boole]
        exact B_E1_R hk hm R S hRm.2 hb
      · have : ∀ P ∈ powersetCard k (univ \ R),
            (if (∃ S, issuedQuery B (B_mod R) t = some S ∧ P ⊆ S ∧ big S) then (1 : ℝ) else 0) =
            0 := by
          intro P _
          rw [if_neg]
          rintro ⟨S', hS', _, hb⟩
          exact hE ⟨S', hS', hb⟩
        rw [sum_congr rfl this, sum_const_zero]
        positivity
    calc _ ≤ ∑ R ∈ powersetCard k (univ : Finset (Fin m)),
          ((m - k).choose k : ℝ) * Real.exp (-(s / 2)) := sum_le_sum hR
      _ = N * Real.exp (-(s / 2)) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, hNval, nsmul_eq_mul]
        ring
  -- E2 bound
  have hE2 : ∀ S ∈ SS, ∑ X : LayerPair m k, (if Disjoint S X.val.2 then (1 : ℝ) else 0) ≤
      N * (1 / s) ^ k := by
    intro S hS
    simp only [SS, mem_filter, mem_univ, true_and] at hS
    have := B_sum_layer (k := k) (fun PR : Finset (Fin m) × Finset (Fin m) =>
      if Disjoint S PR.2 then (1 : ℝ) else 0)
    simp only at this
    rw [this]
    have e : ∀ R ∈ powersetCard k (univ : Finset (Fin m)),
        ∑ P ∈ powersetCard k (univ \ R), (if Disjoint S R then (1 : ℝ) else 0) =
        (if Disjoint S R then (1 : ℝ) else 0) * ((m - k).choose k : ℝ) := by
      intro R hR
      rw [mem_powersetCard] at hR
      rw [sum_const, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin, hR.2]
      simp [mul_comm]
    rw [sum_congr rfl e, ← sum_mul, sum_boole]
    have h := B_E2_S hk hm S hS.2
    rw [hNval]
    calc _ ≤ ((m.choose k : ℝ) * (1 / s) ^ k) * ((m - k).choose k : ℝ) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  -- SS card
  have hSS : (SS.card : ℝ) ≤ 2 ^ q := by
    have h1 : SS.card ≤ ((range q).biUnion (fun t =>
        (univ : Finset (Finset (Fin m))).image (fun R => issuedQuery B (B_mod R) t))).card := by
      apply card_le_card_of_injOn some
      · intro S hS
        simp only [SS, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hS
        obtain ⟨⟨t, ht, R, hR⟩, _⟩ := hS
        simp only [coe_biUnion, coe_range, Set.mem_iUnion, Set.mem_Iio, coe_image, coe_univ,
          Set.image_univ, Set.mem_range]
        exact ⟨t, ht, R, hR⟩
      · intro a _ b _ h; exact Option.some_injective _ h
    have h2 := card_biUnion_le (s := range q) (t := fun t =>
        (univ : Finset (Finset (Fin m))).image (fun R => issuedQuery B (B_mod R) t))
    have h3 : ∑ t ∈ range q, ((univ : Finset (Finset (Fin m))).image
        (fun R => issuedQuery B (B_mod R) t)).card ≤ ∑ t ∈ range q, 2 ^ t :=
      sum_le_sum (fun t _ => B_img_issue B t)
    have h4 := B_geom q
    have : SS.card ≤ 2 ^ q := by omega
    exact_mod_cast this
  -- combine
  have hN0 : 0 ≤ N := by positivity
  calc _ ≤ ∑ X : LayerPair m k, (∑ t ∈ range q, (if E1 t X then (1 : ℝ) else 0) +
        ∑ S ∈ SS, (if Disjoint S X.val.2 then (1 : ℝ) else 0)) := sum_le_sum (fun X _ => hpt X)
    _ = ∑ t ∈ range q, ∑ X : LayerPair m k, (if E1 t X then (1 : ℝ) else 0) +
        ∑ S ∈ SS, ∑ X : LayerPair m k, (if Disjoint S X.val.2 then (1 : ℝ) else 0) := by
      rw [sum_add_distrib, sum_comm, sum_comm (s := univ)]
    _ ≤ ∑ t ∈ range q, N * Real.exp (-(s / 2)) + ∑ S ∈ SS, N * (1 / s) ^ k :=
      add_le_add (sum_le_sum (fun t _ => hE1 t)) (sum_le_sum hE2)
    _ = N * (q * Real.exp (-(s / 2))) + N * (SS.card * (1 / s) ^ k) := by
      rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ N * (q * Real.exp (-(s / 2))) + N * (2 ^ q * (1 / s) ^ k) := by
      gcongr
    _ = _ := by ring


theorem B_tend : Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) / 4) Filter.atTop Filter.atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)

theorem B_asymp : ∃ K : ℕ, 16 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    (layerBudget k : ℝ) * Real.exp (-(Real.sqrt k / 2)) +
      2 ^ (layerBudget k) * (1 / Real.sqrt k) ^ k ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * Real.sqrt k) := by
  have hev := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp B_tend
  have hev2 := hev.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hev2
  refine ⟨max 16 K0, le_max_left _ _, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hK := hK0 k (le_trans (le_max_right _ _) hk)
  simp only [Function.comp] at hK
  set s := Real.sqrt (k : ℝ) with hs_def
  set q := layerBudget k with hq
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkr : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hss : s ^ 2 = k := Real.sq_sqrt hk0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs4 : (4 : ℝ) ≤ s := by nlinarith
  have hlogk : Real.log k ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith); linarith
  have hlog1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlognn : 0 ≤ Real.log k := by linarith
  have hq1 : (q : ℝ) ≤ k * Real.log k / 4 := by
    rw [hq, layerBudget]; exact Nat.floor_le (by positivity)
  -- part 1
  have hp1 : (q : ℝ) * Real.exp (-(s / 2)) ≤ (1 / 2) * Real.exp (-(s / 4)) := by
    have hq2 : (q : ℝ) ≤ s ^ 4 := by
      have : s ^ 4 = (k : ℝ) * k := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hss]; ring
      rw [this]; nlinarith
    have h4 : (s / 4) ^ 4 * Real.exp (-(s / 4)) < 1 / 512 := hK
    have hsplit : Real.exp (-(s / 2)) = Real.exp (-(s / 4)) * Real.exp (-(s / 4)) := by
      rw [← Real.exp_add]; ring_nf
    have he : 0 < Real.exp (-(s / 4)) := Real.exp_pos _
    rw [hsplit]
    have h5 : s ^ 4 * Real.exp (-(s / 4)) ≤ 1 / 2 := by nlinarith
    calc (q : ℝ) * (Real.exp (-(s / 4)) * Real.exp (-(s / 4)))
        ≤ s ^ 4 * (Real.exp (-(s / 4)) * Real.exp (-(s / 4))) := by
          apply mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = (s ^ 4 * Real.exp (-(s / 4))) * Real.exp (-(s / 4)) := by ring
      _ ≤ (1 / 2) * Real.exp (-(s / 4)) := mul_le_mul_of_nonneg_right h5 he.le
  -- part 2
  have hp2 : (2 : ℝ) ^ q * (1 / s) ^ k ≤ (1 / 2) * Real.exp (-(s / 4)) := by
    have h2e : (2 : ℝ) ^ q ≤ Real.exp q := by
      have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      calc (2 : ℝ) ^ q ≤ (Real.exp 1) ^ q := pow_le_pow_left₀ (by norm_num) this q
        _ = Real.exp q := by rw [← Real.exp_nat_mul]; ring_nf
    have hspos : 0 < s := by linarith
    have hinv : (1 / s) ^ k = Real.exp (-(k * Real.log k / 2)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / s by positivity), ← Real.exp_nat_mul]
      congr 1
      rw [one_div, Real.log_inv, hs_def, Real.log_sqrt hk0]; ring
    rw [hinv]
    calc (2 : ℝ) ^ q * Real.exp (-(k * Real.log k / 2))
        ≤ Real.exp q * Real.exp (-(k * Real.log k / 2)) :=
          mul_le_mul_of_nonneg_right h2e (by positivity)
      _ = Real.exp (q - k * Real.log k / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-Real.log 2 - s / 4) := by
          apply Real.exp_le_exp.2
          have hl2 := Real.log_two_lt_d9
          have hsk : s ≤ k / 4 := by nlinarith
          have : (k : ℝ) ≤ k * Real.log k := by nlinarith
          linarith
      _ = (1 / 2) * Real.exp (-(s / 4)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]; ring_nf
  -- part 3
  have hp3 : Real.exp (-(s / 4)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * s) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have hl2 := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  linarith

open Classical in
theorem B_main : ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ^ 2 ≤ m →
      ∀ B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool,
        passingProbability (k := k) B ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-a * Real.sqrt (k : ℝ))) := by
  obtain ⟨K, hK16, hK⟩ := B_asymp
  refine ⟨1 / 4, by norm_num, K, by omega, fun k hk m hm B => ?_⟩
  have hc := B_count (le_trans hK16 hk) hm (layerBudget k) B
  have ha := hK k hk
  unfold passingProbability uniformAverage
  have hnum : (∑ X : LayerPair m k, if PassesWithin B X (layerBudget k) then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (∑ X : LayerPair m k, if PassesWithin B X (layerBudget k) then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    congr 1; funext X; split_ifs <;> simp
  have hden : (Fintype.card (LayerPair m k) : ℝ≥0∞) = ENNReal.ofReal (∑ X : LayerPair m k, (1 : ℝ)) := by
    simp
  rw [hnum, hden]
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ _ := hc
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right ha (by positivity)

end SQ
end SFMQueryLower.EmptyMin

open SFMQueryLower.EmptyMin in
theorem solution :
    ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ k : ℕ, K ≤ k → ∀ m : ℕ, k ^ 2 ≤ m →
      ∀ B : OracleStrategy (Finset (Fin m)) (Fin 3) Bool,
        passingProbability (k := k) B ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-a * Real.sqrt (k : ℝ))) :=
  SFMQueryLower.EmptyMin.SQ.B_main
