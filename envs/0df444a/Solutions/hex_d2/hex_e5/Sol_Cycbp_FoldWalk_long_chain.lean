-- Prove2me | solution 1 for Cycbp.FoldWalk.long_chain
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:48:32.358754+00:00
-- url     : https://prove2.me/submissions/d2b3b45f-5432-49b3-ad6b-9bf422f2180d

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_b4.hex_39.Thm_Cycbp_adj_skip
import Theorems.hex_66.hex_c3.Thm_Cycbp_FoldWalk_midedge
import Theorems.hex_78.hex_97.Thm_Cycbp_adj_seg

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

universe u

/-- The positions of the chain: `0`, then `c − j_t, …, c − j_0`, then `c + 1 + j'_0, …, c + 1 + j'_t`,
then `L`. -/
private def longChainPos (t c j0 j0' B L : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ t + 1 then c - (j0 + (t + 1 - n) * B)
  else if n ≤ 2 * t + 2 then c + 1 + j0' + (n - (t + 2)) * B else L

end Cycbp

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) {i B h t j0 j0' : ℕ} (hi : 3 ≤ i) (hB : B = (k - 1) ^ (i - 1))
    (hh : 2 * h + (k - 1) = B) (ht : 2 * t + 4 = k)
    (hj : (j0 = h ∧ j0' = h + (k - 2)) ∨ (j0 = h + (k - 1) ∧ j0' + 1 = h))
    (hjt : j0 + t * B < L - 1 - c) (hjt' : j0' + t * B < L - 1 - c)
    (hv : InSig k ((B : ℤ) - ((c : ℤ) - ((j0 : ℤ) + t * B))))
    (hw : InSig k ((B : ℤ) - (((L : ℤ) - 1 - c) - ((j0' : ℤ) + t * B))))
    (hrv : 2 * (k - 1) ≤ c + 1) (hrw : 2 * (k - 1) ≤ L - c) :
    (proc k G i).Adj (u 0) (u L) := by
  classical
  have hW : ∀ p, p < L → G.Adj (u p) (u (p + 1)) := hf.walk
  have hU : ∀ p q, p ≤ L → q ≤ L → u p = u q → p = q ∨ p + q = 2 * c + 1 := by
    intro p q hp hq e
    rcases lt_trichotomy p q with h1 | h1 | h1
    · exact Or.inr (hf.sym p q h1 hq e)
    · exact Or.inl h1
    · have := hf.sym q p h1 hp e.symm
      omega
  have hB' : (k - 1) ^ (i - 1) = B := hB.symm
  have hB3 : k + 1 ≤ B := by
    have h1 : (k - 1) ^ 2 ≤ (k - 1) ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : k + 1 ≤ (k - 1) ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      rw [show m + 4 - 1 = m + 3 by omega]
      nlinarith
    omega
  have hmono : ∀ s s', s ≤ s' → s * B ≤ s' * B := fun s s' h => Nat.mul_le_mul_right _ h
  have hgap : ∀ s s', s < s' → s * B + B ≤ s' * B := fun s s' h => by
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact this
  have hcross : ∀ s s', j0 + s * B ≠ j0' + s' * B := by
    intro s s' e
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Nat.lt_or_ge s' s with h3 | h3
      · have := hgap s' s h3
        omega
      · have := hmono s s' h3
        omega
    · rcases Nat.lt_or_ge s s' with h3 | h3
      · have := hgap s s' h3
        omega
      · have := hmono s' s h3
        omega
  have hcinj : ∀ s s', s * B = s' * B → s = s' := fun s s' e =>
    Nat.eq_of_mul_eq_mul_right (by omega) e
  set pos := longChainPos t c j0 j0' B L with hpos
  have pL : ∀ s, s ≤ t → pos (t + 1 - s) = c - (j0 + s * B) := by
    intro s hs
    simp only [hpos, longChainPos, if_neg (show t + 1 - s ≠ 0 by omega),
      if_pos (show t + 1 - s ≤ t + 1 by omega), show t + 1 - (t + 1 - s) = s by omega]
  have pR : ∀ s, s ≤ t → pos (t + 2 + s) = c + 1 + j0' + s * B := by
    intro s hs
    simp only [hpos, longChainPos, if_neg (show t + 2 + s ≠ 0 by omega),
      if_neg (show ¬ t + 2 + s ≤ t + 1 by omega), if_pos (show t + 2 + s ≤ 2 * t + 2 by omega),
      show t + 2 + s - (t + 2) = s by omega]
  have p0 : pos 0 = 0 := by simp [hpos, longChainPos]
  have pE : pos (2 * t + 3) = L := by
    simp only [hpos, longChainPos, if_neg (show 2 * t + 3 ≠ 0 by omega),
      if_neg (show ¬ 2 * t + 3 ≤ t + 1 by omega), if_neg (show ¬ 2 * t + 3 ≤ 2 * t + 2 by omega)]
  -- skip edges along either arm
  have hskip : ∀ p, p + B ≤ L → (p + B ≤ c ∨ c + 1 ≤ p) →
      (proc k G (i - 1)).Adj (u p) (u (p + B)) := by
    intro p hp hside
    have := adj_skip (G := G) (k := k) (by omega) (i - 1) (u := u) (p := p)
      (fun t' ht' => hW (p + t') (by rw [hB'] at ht'; omega))
      (fun s t' hs ht' e => by
        rw [hB'] at hs ht'
        rcases hU _ _ (by omega) (by omega) e with h1 | h1 <;> omega)
    rwa [hB'] at this
  have hBZ : ((k : ℤ) - 1) ^ (i - 1) = (B : ℤ) := by
    rw [hB]
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    rfl
  -- the two end edges
  have hendL : (proc k G (i - 1)).Adj (u 0) (u (c - (j0 + t * B))) := by
    have hle : j0 + t * B ≤ c := by omega
    have := adj_seg (G := G) hk heven (m := c + 1) (by omega) (u := u) (p0 := 0)
      (fun t' ht' => by rw [Nat.zero_add]; exact hW t' (by omega))
      (fun s t' hs ht' e => by
        rw [Nat.zero_add, Nat.zero_add] at e
        rcases hU s t' (by omega) (by omega) e with h1 | h1 <;> omega)
      (a := 0) (a' := c - (j0 + t * B)) le_rfl (by omega) (by omega) (show 1 ≤ i - 1 by omega)
      (by
        rw [hBZ, Nat.cast_sub hle]
        push_cast
        convert hv using 2
        ring)
    exact this
  have hendR : (proc k G (i - 1)).Adj (u (c + 1 + j0' + t * B)) (u L) := by
    have := adj_seg (G := G) hk heven (m := L - c) (by omega) (u := u) (p0 := c + 1)
      (fun t' ht' => by
        have := hW (c + 1 + t') (by omega)
        exact this)
      (fun s t' hs ht' e => by
        rcases hU _ _ (by omega) (by omega) e with h1 | h1 <;> omega)
      (a := c + 1 + j0' + t * B) (a' := L) (by omega) (by omega) (by omega)
      (show 1 ≤ i - 1 by omega)
      (by
        rw [hBZ]
        push_cast
        convert hw using 2
        ring)
    exact this
  -- the crossing edge
  have hmid : (proc k G (i - 1)).Adj (u (c - j0)) (u (c + 1 + j0')) := by
    have hme := hf.midedge hk heven (i := i - 1) (h := h) (by omega) (by rw [hB']; exact hh)
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hme.1 (by omega) (by omega)
      rw [show c + h + (k - 1) = c + 1 + j0' by omega, ← h1] at this
      exact this
    · have := hme.2 (by omega) (by omega)
      rw [show c - h - (k - 1) = c - j0 by omega, show c + h = c + 1 + j0' by omega] at this
      exact this
  -- adjacency along the chain
  have hadjP : ∀ n, n + 1 < k → (proc k G (i - 1)).Adj (u (pos n)) (u (pos (n + 1))) := by
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      have e1 : pos (0 + 1) = c - (j0 + t * B) := by
        rw [← pL t le_rfl]; congr 1; omega
      rw [p0, e1]
      exact hendL
    by_cases hn1 : n ≤ t
    · obtain ⟨s, hs⟩ : ∃ s, s = t - n := ⟨_, rfl⟩
      have e1 : pos n = c - (j0 + (s + 1) * B) := by
        rw [← pL (s + 1) (by omega)]; congr 1; omega
      have e2 : pos (n + 1) = c - (j0 + s * B) := by
        rw [← pL s (by omega)]; congr 1; omega
      have hst := hmono (s + 1) t (by omega)
      rw [Nat.succ_mul] at hst e1
      rw [e1, e2]
      have := hskip (c - (j0 + (s * B + B))) (by omega) (Or.inl (by omega))
      rwa [show c - (j0 + (s * B + B)) + B = c - (j0 + s * B) by omega] at this
    by_cases hn2 : n = t + 1
    · subst hn2
      have e1 := pL 0 (Nat.zero_le _)
      have e2 := pR 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at e1
      rw [Nat.zero_mul, Nat.add_zero] at e1 e2
      rw [Nat.add_zero] at e2
      rw [e1, show t + 1 + 1 = t + 2 by omega, e2]
      exact hmid
    by_cases hn3 : n ≤ 2 * t + 1
    · obtain ⟨s, hs⟩ : ∃ s, s = n - (t + 2) := ⟨_, rfl⟩
      have e1 : pos n = c + 1 + j0' + s * B := by
        rw [← pR s (by omega)]; congr 1; omega
      have e2 : pos (n + 1) = c + 1 + j0' + (s + 1) * B := by
        rw [← pR (s + 1) (by omega)]; congr 1; omega
      have hst := hmono (s + 1) t (by omega)
      rw [Nat.succ_mul] at hst e2
      rw [e1, e2]
      have := hskip (c + 1 + j0' + s * B) (by omega) (Or.inr (by omega))
      rwa [show c + 1 + j0' + s * B + B = c + 1 + j0' + (s * B + B) by omega] at this
    · have hn4 : n = t + 2 + t := by omega
      rw [hn4, pR t le_rfl, show t + 2 + t + 1 = 2 * t + 3 by omega, pE]
      exact hendR
  -- classification of the chain indices
  have hcls : ∀ n, n < k → (n = 0 ∧ pos n = 0) ∨
      (∃ s, s ≤ t ∧ n = t + 1 - s ∧ pos n = c - (j0 + s * B) ∧ j0 + s * B < L - 1 - c) ∨
      (∃ s, s ≤ t ∧ n = t + 2 + s ∧ pos n = c + 1 + j0' + s * B ∧ j0' + s * B < L - 1 - c) ∨
      (n = 2 * t + 3 ∧ pos n = L) := by
    intro n hn
    by_cases h0 : n = 0
    · exact Or.inl ⟨h0, h0 ▸ p0⟩
    by_cases h1 : n ≤ t + 1
    · refine Or.inr (Or.inl ⟨t + 1 - n, by omega, by omega, ?_, ?_⟩)
      · rw [← pL (t + 1 - n) (by omega)]; congr 1; omega
      · have := hmono (t + 1 - n) t (by omega)
        omega
    by_cases h2 : n ≤ 2 * t + 2
    · refine Or.inr (Or.inr (Or.inl ⟨n - (t + 2), by omega, by omega, ?_, ?_⟩))
      · rw [← pR (n - (t + 2)) (by omega)]; congr 1; omega
      · have := hmono (n - (t + 2)) t (by omega)
        omega
    · have h3 : n = 2 * t + 3 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨h3, h3 ▸ pE⟩))
  have hinjP : ∀ a b, a < k → b < k → u (pos a) = u (pos b) → a = b := by
    intro a b ha hb e
    rcases hcls a ha with ⟨rfl, hpa⟩ | ⟨s, hs, rfl, hpa, hsb⟩ | ⟨s, hs, rfl, hpa, hsb⟩ | ⟨rfl, hpa⟩ <;>
    rcases hcls b hb with ⟨rfl, hpb⟩ | ⟨s', hs', rfl, hpb, hsb'⟩ | ⟨s', hs', rfl, hpb, hsb'⟩ |
      ⟨rfl, hpb⟩ <;>
    (try rw [hpa] at e) <;> (try rw [hpb] at e) <;>
    first
      | rfl
      | exact absurd e hne
      | exact absurd e.symm hne
      | (rcases hU _ _ (by omega) (by omega) e with h1 | h1 <;> first
          | omega
          | (have := hcinj s s' (by omega); omega)
          | (have := hcross s s'; omega)
          | (have := hcross s' s; omega))
  have hpath : IsPathFn (proc k G (i - 1)) k (fun n => u (pos n)) (u 0) (u L) :=
    ⟨by omega, by simp only [p0],
      by
        show u (pos (k - 1)) = u L
        rw [show k - 1 = 2 * t + 3 by omega, pE],
      hadjP, hinjP⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [proc_succ]
  rw [Nat.add_sub_cancel] at hpath
  exact Or.inr ⟨hne, hpath.hasKPath⟩
