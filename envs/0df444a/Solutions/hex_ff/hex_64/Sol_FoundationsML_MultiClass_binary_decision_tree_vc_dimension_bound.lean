-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_decision_tree_vc_dimension_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:20:18.160053+00:00
-- url     : https://prove2.me/submissions/5847c5a6-e5e4-4445-b687-b874df0d0245

import Mathlib
import Definitions.hex_0d.hex_09.Def_FoundationsML_MultiClass_BinaryFeatureTree
import Definitions.hex_50.hex_05.Def_FoundationsML_RademacherVC_GrowthFunction

open FoundationsML.MultiClass FoundationsML.RademacherVC

namespace DTVCAux

def enc {N : ℕ} : BinFeatureTree N → List (Bool ⊕ Fin N)
  | .leaf b => [Sum.inl b]
  | .node i l r => Sum.inr i :: (enc l ++ enc r)

lemma enc_length {N : ℕ} (T : BinFeatureTree N) : (enc T).length = T.size := by
  induction T with
  | leaf b => simp [enc, BinFeatureTree.size]
  | node i l r ihl ihr => simp [enc, BinFeatureTree.size, ihl, ihr]

lemma enc_prefix {N : ℕ} (t : BinFeatureTree N) : ∀ (t' : BinFeatureTree N)
    (l l' : List (Bool ⊕ Fin N)), enc t ++ l = enc t' ++ l' → t = t' ∧ l = l' := by
  induction t with
  | leaf b =>
    intro t' l l' h
    cases t' with
    | leaf b' => simp [enc] at h; exact ⟨by rw [h.1], h.2⟩
    | node i' a' c' => simp [enc] at h
  | node i a c iha ihc =>
    intro t' l l' h
    cases t' with
    | leaf b' => simp [enc] at h
    | node i' a' c' =>
      simp only [enc, List.cons_append, List.cons.injEq, List.append_assoc] at h
      obtain ⟨hi, h2⟩ := h
      obtain ⟨ha, h3⟩ := iha a' _ _ h2
      obtain ⟨hc, h4⟩ := ihc c' _ _ h3
      exact ⟨by rw [Sum.inr.inj hi, ha, hc], h4⟩

lemma enc_inj {N : ℕ} {t t' : BinFeatureTree N} (h : enc t = enc t') : t = t' :=
  (enc_prefix t t' [] [] (by simpa using h)).1

end DTVCAux

open DTVCAux in
theorem solution (N n m : ℕ) (hm : GrowthFunction (binTreeClass N n) m = 2 ^ m) :
    2 ^ m ≤ (N + 3) ^ n ∧ (m : ℝ) ≤ n * Real.logb 2 (N + 3) ∧
      (2 ≤ N → (m : ℝ) ≤ 3 * n * Real.logb 2 N) := by
  classical
  have key : ∀ x : Fin m → (Fin N → Bool),
      Nat.card {t : Fin m → Bool // ∃ h ∈ binTreeClass N n, t = h ∘ x} ≤ (N + 3) ^ n := by
    intro x
    have hex : ∀ t : {t : Fin m → Bool // ∃ h ∈ binTreeClass N n, t = h ∘ x},
        ∃ T : BinFeatureTree N, T.size ≤ n ∧ t.1 = T.eval ∘ x := by
      rintro ⟨t, h, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, rfl⟩
    choose T hT ht using hex
    let f : {t : Fin m → Bool // ∃ h ∈ binTreeClass N n, t = h ∘ x} →
        (Fin n → Option (Bool ⊕ Fin N)) := fun t j => (enc (T t))[j.val]?
    have hf : Function.Injective f := by
      intro t1 t2 h12
      have henc : enc (T t1) = enc (T t2) := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < n
        · exact congrFun h12 ⟨i, hi⟩
        · have l1 := enc_length (T t1)
          have l2 := enc_length (T t2)
          have s1 := hT t1
          have s2 := hT t2
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hTT := enc_inj henc
      apply Subtype.ext
      rw [ht t1, ht t2, hTT]
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card (α := Fin n → Option (Bool ⊕ Fin N)), Fintype.card_fun,
      Fintype.card_option, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin] at this
    calc _ ≤ (2 + N + 1) ^ n := this
      _ = (N + 3) ^ n := by ring
  have hGF : GrowthFunction (binTreeClass N n) m ≤ (N + 3) ^ n := ciSup_le key
  have h1 : 2 ^ m ≤ (N + 3) ^ n := hm ▸ hGF
  have h1R : (2 : ℝ) ^ m ≤ ((N : ℝ) + 3) ^ n := by exact_mod_cast h1
  have h2 : (m : ℝ) ≤ n * Real.logb 2 (N + 3) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1R
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  refine ⟨h1, h2, fun hN => ?_⟩
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : Real.logb 2 ((N : ℝ) + 3) ≤ 3 * Real.logb 2 N := by
    have hle : (N : ℝ) + 3 ≤ (N : ℝ) ^ 3 := by nlinarith [mul_le_mul hNR hNR (by norm_num) (by linarith : (0:ℝ) ≤ N)]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rwa [Real.logb_pow] at this
  calc (m : ℝ) ≤ n * Real.logb 2 (N + 3) := h2
    _ ≤ n * (3 * Real.logb 2 N) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = 3 * n * Real.logb 2 N := by ring
