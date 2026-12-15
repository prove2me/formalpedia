-- Prove2me | solution 1 for MatchIndiff.PublicSM.lemma_D_17_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:08:32.821478+00:00
-- url     : https://prove2.me/submissions/c62669d5-70cd-4f99-bd2d-9b48994e03cf

import Mathlib
import Definitions.hex_2c.hex_4f.Def_MatchIndiff_PublicSM_Model
import Definitions.hex_38.hex_b0.Def_MatchIndiff_PublicSM_Tape

open MatchIndiff.PublicSM

lemma p2m_lenfilt {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih] <;> omega

lemma p2m_len_pubPairs {n m : ℕ} (Q : Fin m → Fin n → ℕ) : (pubPairs Q).length = mQ Q := by
  simp only [pubPairs, mQ, List.length_flatMap, List.length_map, Finset.card_filter]
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro h _
  rw [p2m_lenfilt, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro d _
  by_cases hq : Q h d = 0 <;> simp [hq]

lemma p2m_zip_any {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] (f : α → Bool) (a : α) (l : List α) :
    (l.zip (l.map f)).any (fun x => x.1 == a && x.2) = (decide (a ∈ l) && f a) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.any_cons, ih, List.mem_cons]
    by_cases hb : b = a
    · subst hb; by_cases hf : f b <;> simp [hf]
    · have : (b == a) = false := by simpa using hb
      simp [this, Ne.symm hb]

lemma p2m_maskE_eq {n m : ℕ} (Q : Fin m → Fin n → ℕ) (P : Fin n → Fin m → ℕ) :
    maskE Q ((pubPairs Q).map (fun x => decide (P x.2 x.1 ≠ 0))) = trueE Q P := by
  funext d h
  simp only [maskE, trueE]
  rw [p2m_zip_any]
  simp [pubPairs]

lemma p2m_maskE_mem {n m : ℕ} (Q : Fin m → Fin n → ℕ) (mask : List Bool) (d : Fin n) (h : Fin m)
    (hm : maskE Q mask d h = true) : Q h d ≠ 0 := by
  simp only [maskE, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨x, hx, h1, _⟩ := hm
  have := List.of_mem_zip hx
  rw [h1] at this
  simpa [pubPairs] using this.1

def p2m_enc : Ans → List Bool
  | .better => [false, false]
  | .tie => [false, true]
  | .worse => [true, false]

lemma p2m_dec_enc (a : Ans) : ∃ b₁ b₂, p2m_enc a = [b₁, b₂] ∧ decodeAns b₁ b₂ = some a := by
  cases a <;> exact ⟨_, _, rfl, rfl⟩

lemma p2m_replay_enc {n m : ℕ} (next : List Ans → Option (Fin n × Fin m × Fin m))
    (rest : List Ans) : ∀ acc : List Ans,
    (∀ k < rest.length, (next (acc ++ rest.take k)).isSome) → next (acc ++ rest) = none →
    replay next acc (rest.flatMap p2m_enc) = some (acc ++ rest) := by
  induction rest with
  | nil =>
    intro acc _ hn
    simp only [List.append_nil] at hn
    simp [replay, hn]
  | cons a rest ih =>
    intro acc hs hn
    obtain ⟨b₁, b₂, he, hd⟩ := p2m_dec_enc a
    have h0 := hs 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h0
    have ih' := ih (acc ++ [a]) (by
      intro k hk
      have := hs (k + 1) (by simp; omega)
      simpa using this) (by simpa using hn)
    rw [List.flatMap_cons, he]
    simp only [List.cons_append, List.nil_append]
    unfold replay
    rw [hq]
    simp only [hd, ih']
    simp

lemma p2m_replay_fwd {n m : ℕ} (next : List Ans → Option (Fin n × Fin m × Fin m)) :
    ∀ (N : ℕ) (tape : List Bool), tape.length ≤ N → ∀ (acc ans : List Ans),
    replay next acc tape = some ans →
    ∃ rest, ans = acc ++ rest ∧ next ans = none ∧
      ∀ k < rest.length, (next (acc ++ rest.take k)).isSome := by
  intro N
  induction N with
  | zero =>
    intro tape ht acc ans h
    have : tape = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    unfold replay at h
    cases hn : next acc with
    | none => rw [hn] at h; simp at h; subst h; exact ⟨[], by simp, hn, by simp⟩
    | some q => rw [hn] at h; simp at h
  | succ N ih =>
    intro tape ht acc ans h
    unfold replay at h
    cases hn : next acc with
    | none =>
      rw [hn] at h
      cases tape with
      | nil => simp at h; subst h; exact ⟨[], by simp, hn, by simp⟩
      | cons _ _ => simp at h
    | some q =>
      rw [hn] at h
      match tape, ht, h with
      | b₁ :: b₂ :: r, ht, h =>
        simp only at h
        cases hd : decodeAns b₁ b₂ with
        | none => rw [hd] at h; simp at h
        | some a =>
          rw [hd] at h
          simp only at h
          obtain ⟨rest, h1, h2, h3⟩ := ih r (by simp at ht; omega) _ _ h
          refine ⟨a :: rest, by simp [h1], h2, ?_⟩
          intro k hk
          cases k with
          | zero => simp [hn]
          | succ k =>
            have := h3 k (by simp at hk; omega)
            simpa using this

theorem solution {n m : ℕ} (hn : 0 < n) (Q : Fin m → Fin n → ℕ) (P : Fin n → Fin m → ℕ)
    (hQ : ∀ h, IsRow (Q h)) (hP : ∀ i, IsRow (P i)) (proc : Procedure n m) :
    (∀ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) →
      maskE Q (board.take (pubPairs Q).length) = trueE Q P ∧
        ∃ ans, replay (proc (trueE Q P)) [] (board.drop (pubPairs Q).length) = some ans ∧
          IsTrueRun proc (trueE Q P) P ans) ∧
    (∀ ans : List Ans, IsTrueRun proc (trueE Q P) P ans →
      ans.length ≤ (Finset.univ.filter (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card →
      ∃ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) ∧
        board.length ≤ mQ Q + 2 * (Finset.univ.filter
          (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card) := by
  constructor
  · intro board hall
    have hmask : maskE Q (board.take (pubPairs Q).length) = trueE Q P := by
      funext d h
      have H := hall d
      simp only [tapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at H
      obtain ⟨⟨_, hown⟩, _⟩ := H
      by_cases hq : Q h d = 0
      · have h1 : maskE Q (board.take (pubPairs Q).length) d h = false := by
          by_contra hc
          exact p2m_maskE_mem Q _ d h (by simpa using hc) hq
        rw [h1]; simp [trueE, hq]
      · have := hown h (List.mem_finRange h)
        simp [hq] at this
        rw [this]; simp [trueE, hq]
    refine ⟨hmask, ?_⟩
    have H0 := hall ⟨0, hn⟩
    simp only [tapeCheck, Bool.and_eq_true] at H0
    obtain ⟨_, H0⟩ := H0
    rw [hmask] at H0
    cases hrep : replay (proc (trueE Q P)) [] (board.drop (pubPairs Q).length) with
    | none => rw [hrep] at H0; simp at H0
    | some ans =>
      refine ⟨ans, rfl, ?_, ?_⟩
      · intro k
        obtain ⟨rest, h1, h2, h3⟩ := p2m_replay_fwd (proc (trueE Q P)) _ _ le_rfl [] ans hrep
        simp only [List.nil_append] at h1 h3
        subst h1
        obtain ⟨⟨d, h, g⟩, hq⟩ := Option.isSome_iff_exists.mp (h3 k k.isLt)
        refine ⟨d, h, g, hq, ?_⟩
        have H := hall d
        simp only [tapeCheck, Bool.and_eq_true] at H
        obtain ⟨_, H⟩ := H
        rw [hmask, hrep] at H
        simp only [List.all_eq_true] at H
        have := H ⟨k, k.isLt⟩ (List.mem_finRange _)
        simp only [hq] at this
        simpa using this
      · obtain ⟨rest, h1, h2, h3⟩ := p2m_replay_fwd (proc (trueE Q P)) _ _ le_rfl [] ans hrep
        exact h2
  · intro ans hrun hlen
    refine ⟨(pubPairs Q).map (fun x => decide (P x.2 x.1 ≠ 0)) ++ ans.flatMap p2m_enc, ?_, ?_⟩
    · intro d
      have hrep : replay (proc (trueE Q P)) [] (ans.flatMap p2m_enc) = some ans := by
        have := p2m_replay_enc (proc (trueE Q P)) ans [] (by
          intro k hk
          obtain ⟨d, h, g, hq, _⟩ := hrun.1 ⟨k, hk⟩
          simp [hq]) (by simpa using hrun.2)
        simpa using this
      have htk : ((pubPairs Q).map (fun x => decide (P x.2 x.1 ≠ 0)) ++ ans.flatMap p2m_enc).take
          (pubPairs Q).length = (pubPairs Q).map (fun x => decide (P x.2 x.1 ≠ 0)) :=
        List.take_left' (by simp)
      have hdr : ((pubPairs Q).map (fun x => decide (P x.2 x.1 ≠ 0)) ++ ans.flatMap p2m_enc).drop
          (pubPairs Q).length = ans.flatMap p2m_enc :=
        List.drop_left' (by simp)
      simp only [tapeCheck, htk, hdr, p2m_maskE_eq, hrep]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨by simp, ?_⟩, ?_⟩
      · intro h _
        by_cases hq : Q h d = 0 <;> simp [trueE, hq]
      · intro k _
        obtain ⟨d', h, g, hq, ha⟩ := hrun.1 k
        rw [hq]
        by_cases hd : d' = d
        · subst hd; simpa using ha
        · simp [hd]
    · simp only [List.length_append, List.length_map, p2m_len_pubPairs, List.length_flatMap]
      have : (ans.map (fun a => (p2m_enc a).length)).sum = 2 * ans.length := by
        have : ∀ a, (p2m_enc a).length = 2 := by intro a; cases a <;> rfl
        simp [this, mul_comm]
      rw [this]
      omega
