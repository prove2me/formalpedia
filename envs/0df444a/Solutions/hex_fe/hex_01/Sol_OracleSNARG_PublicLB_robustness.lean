-- Prove2me | solution 1 for OracleSNARG.PublicLB.robustness
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:40:58.349679+00:00
-- url     : https://prove2.me/submissions/233bd0a5-aaea-4e3e-a486-fa75cf31d647

import Mathlib
import Definitions.hex_47.hex_c2.Def_OracleSNARG_PublicLB_Majority
import Definitions.hex_fa.hex_ba.Def_OracleSNARG_PublicLB_Algorithms
import Definitions.hex_23.hex_80.Def_OracleSNARG_PublicLB_Scheme
import Definitions.hex_05.hex_39.Def_OracleSNARG_PublicLB_ProofObjects

section
set_option autoImplicit false

namespace OracleSNARG.Dev.Core
open OracleSNARG.PublicLB

theorem queries_length_le {α : Type} (t : QTree α) (O : Oracle) :
    (t.queries O).length ≤ t.depth := by
  induction t with
  | leaf a => simp [QTree.queries, QTree.depth]
  | query u k ih =>
    simp only [QTree.queries, QTree.depth, List.length_cons]
    have := ih (O u)
    have h2 : (k (O u)).depth ≤ max (k false).depth (k true).depth := by
      cases O u
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega

theorem pairEnc_inj {x y : List Bool} {i j : ℕ} (h : pairEnc x i = pairEnc y j) :
    x = y ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [pairEnc] using h
    | succ j => simp [pairEnc, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [pairEnc, List.replicate_succ] at h
    | succ j =>
      simp only [pairEnc, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih (j := j) (by simpa [pairEnc] using h)
      exact ⟨this.1, by omega⟩

/-- The ones of the row of `Ohr` at `xcrs crs'` are among `Iset`. -/
theorem Ohr_true_imp (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) {k : ℕ} (h : Hash (n lam) k)
    (r : Fin (S.prover lam).coins → Bool) (crs : List Bool) (hc : crs.length < n lam)
    (h0 : h (toVec (n lam) (xcrs (n lam) crs)) = fun _ => false) (i : ℕ) (hi : i < N lam)
    (ho : Ohr S n N lam h r (pairEnc (xcrs (n lam) crs) i) = true) :
    i ∈ Iset S n N lam crs r := by
  by_contra hn
  unfold Ohr at ho
  rw [if_pos ⟨crs, i, hc, hi, rfl, h0, hn⟩] at ho
  exact absurd ho (by simp)

theorem ones_row_le (S : Scheme) (n N : ℕ → ℕ) (lam : ℕ) {k : ℕ} (h : Hash (n lam) k)
    (r : Fin (S.prover lam).coins → Bool) (ℓ : ℕ)
    (hV : ∀ crs x π, (S.verifier lam crs x π).depth ≤ ℓ)
    (crs : List Bool) (hc : crs.length < n lam)
    (h0 : h (toVec (n lam) (xcrs (n lam) crs)) = fun _ => false) :
    ones (row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs)) ≤ ℓ := by
  classical
  set T := (verifierRun S n lam crs r).queries O1 with hT
  have hlen : T.length ≤ ℓ := le_trans (queries_length_le _ _) (hV _ _ _)
  have : (Finset.univ.filter fun i : Fin (N lam) =>
      row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) i = true).card ≤ T.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => pairEnc (xcrs (n lam) crs) i.val)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      have := Ohr_true_imp S n N lam h r crs hc h0 i.val i.isLt hi
      simpa [Iset, Qset, hT] using this.2
    · intro i _ j _ hij
      exact Fin.ext (pairEnc_inj hij).2
  exact le_trans this (le_trans (List.toFinset_card_le _) hlen)

end OracleSNARG.Dev.Core
end

section
set_option autoImplicit false

namespace OracleSNARG.PublicLB
open OracleSNARG.PublicLB OracleSNARG.Dev.Core

theorem chk_robustness (n N ℓ : ℕ → ℕ) (S : Scheme) (lam : ℕ)
    (hV : ∀ crs x π, (S.verifier lam crs x π).depth ≤ ℓ lam)
    (hℓN : 8 * ℓ lam ≤ N lam) {k : ℕ} (h : Hash (n lam) k)
    (r : Fin (S.prover lam).coins → Bool) (x : List Bool) :
    Robust (1 / 4) (Ohr S n N lam h r) (N lam) x := by
  classical
  have ones_le : ∀ {M : ℕ} (a : Fin M → Bool), ones a ≤ M := by
    intro M a
    unfold ones
    calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := by simp
  by_cases hz : ∃ crs, crs.length < n lam ∧ xcrs (n lam) crs = x ∧
      h (toVec (n lam) x) = fun _ => false
  · obtain ⟨crs, hc, hx, h0⟩ := hz
    subst hx
    have hones := ones_row_le S n N lam h r (ℓ lam) hV crs hc h0
    right
    intro a ha
    have hm : N lam < 2 * ones a := by simpa [maj] using ha
    have hsub : (Finset.univ.filter fun i => a i = true) ⊆
        (Finset.univ.filter fun i => a i ≠ row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) i) ∪
        (Finset.univ.filter fun i => row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases hr : row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) i = true
      · exact Or.inr hr
      · left; rw [hi]; exact fun e => hr e.symm
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h3 : ones a ≤ err (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) a +
        ones (row (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs)) := hcard
    have h4 : N lam ≤ 4 * err (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) a := by omega
    have h5 : (N lam : ℝ) ≤ 4 * (err (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) a : ℝ) := by
      exact_mod_cast h4
    linarith
  · have hall : ∀ i : Fin (N lam), row (Ohr S n N lam h r) (N lam) x i = true := by
      intro i
      unfold row Ohr
      rw [if_neg (by
        rintro ⟨crs', i', hc', hi', hu, h0', _⟩
        obtain ⟨hx, _⟩ := pairEnc_inj hu
        apply hz
        refine ⟨crs', hc', hx.symm, ?_⟩
        rw [hx]; exact h0')]
    rcases Nat.eq_zero_or_pos (N lam) with h0 | h0
    · right
      intro a ha
      have hm : N lam < 2 * ones a := by simpa [maj] using ha
      have := ones_le a
      omega
    · left
      unfold C maj
      have : ones (row (Ohr S n N lam h r) (N lam) x) = N lam := by
        unfold ones
        rw [Finset.filter_true_of_mem (fun i _ => hall i)]
        simp
      rw [this]; simp; omega

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_robustness := @OracleSNARG.PublicLB.chk_robustness
