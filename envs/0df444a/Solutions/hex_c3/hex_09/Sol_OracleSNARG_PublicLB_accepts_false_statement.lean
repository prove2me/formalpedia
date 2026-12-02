-- Prove2me | solution 1 for OracleSNARG.PublicLB.accepts_false_statement
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:40:58.578983+00:00
-- url     : https://prove2.me/submissions/d5649320-a269-4673-948c-7210a1cc85be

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

theorem eval_congr {α : Type} (t : QTree α) (O O' : Oracle)
    (h : ∀ u ∈ t.queries O, O' u = O u) : t.eval O' = t.eval O := by
  induction t with
  | leaf a => simp [QTree.eval]
  | query u k ih =>
    simp only [QTree.queries, List.mem_cons, forall_eq_or_imp] at h
    simp only [QTree.eval]
    rw [h.1]
    exact ih (O u) (fun v hv => h.2 v hv)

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

theorem append_true_inj {l1 l2 : List Bool} {a b : ℕ}
    (h : l1 ++ true :: List.replicate a false = l2 ++ true :: List.replicate b false) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons c l2' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, h2⟩ := h
      have : true ∈ List.replicate a false := by
        rw [h2]; simp
      simp at this
  | cons c l1' ih =>
    cases l2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, h2⟩ := h
      have : true ∈ List.replicate b false := by
        rw [← h2]; simp
      simp at this
    | cons d l2' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1, ih h.2]

theorem xcrs_inj (n : ℕ) {c c' : List Bool} (h : xcrs n c = xcrs n c') : c = c' :=
  append_true_inj h

theorem xcrs_length (n : ℕ) {c : List Bool} (h : c.length < n) : (xcrs n c).length = n := by
  simp [xcrs]; omega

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

theorem chk_accepts_false_statement (n N ℓ : ℕ → ℕ) (S : Scheme) (lam : ℕ)
    (hV : ∀ crs x π, (S.verifier lam crs x π).depth ≤ ℓ lam)
    (hℓN : 8 * ℓ lam ≤ N lam) (crs : List Bool) (hcrs : crs.length < n lam)
    (r : Fin (S.prover lam).coins → Bool)
    (hacc : (verifierRun S n lam crs r).eval O1 = true)
    {k : ℕ} (h : Hash (n lam) k) (hE : EventE S n N lam crs r h) :
    (Bset S n N lam crs r).encard ≤ (ℓ lam : ℕ∞) ∧
      C (Ohr S n N lam h r) (N lam) (xcrs (n lam) crs) = false ∧
      (verifierRun S n lam crs r).eval (Ohr S n N lam h r) = true := by
  classical
  have hlen : ((verifierRun S n lam crs r).queries O1).length ≤ ℓ lam :=
    le_trans (queries_length_le _ _) (hV _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- encard of Bset
    have hinj : Set.InjOn (fun u : List Bool => u) (Bset S n N lam crs r) := fun _ _ _ _ h => h
    let f : List Bool → List Bool := fun u =>
      if hh : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r then pairEnc u hh.choose else u
    have hf : Set.InjOn f (Bset S n N lam crs r) := by
      intro u hu v hv huv
      have hu' : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r := hu.2.2
      have hv' : ∃ i, i < N lam ∧ pairEnc v i ∈ Qset S n lam crs r := hv.2.2
      simp only [f, dif_pos hu', dif_pos hv'] at huv
      exact (pairEnc_inj huv).1
    have hsub : f '' Bset S n N lam crs r ⊆ ↑((verifierRun S n lam crs r).queries O1).toFinset := by
      rintro _ ⟨u, hu, rfl⟩
      have hu' : ∃ i, i < N lam ∧ pairEnc u i ∈ Qset S n lam crs r := hu.2.2
      simp only [f, dif_pos hu']
      simpa [Qset] using hu'.choose_spec.2
    calc (Bset S n N lam crs r).encard = (f '' Bset S n N lam crs r).encard := (hf.encard_image).symm
      _ ≤ (↑((verifierRun S n lam crs r).queries O1).toFinset : Set (List Bool)).encard :=
          Set.encard_le_encard hsub
      _ = (((verifierRun S n lam crs r).queries O1).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (ℓ lam : ℕ∞) := by
          exact_mod_cast le_trans (List.toFinset_card_le _) hlen
  · have hones := ones_row_le S n N lam h r (ℓ lam) hV crs hcrs hE.1
    unfold C maj
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · rw [← hacc]
    apply eval_congr
    intro u hu
    have hu' : u ∈ Qset S n lam crs r := hu
    unfold Ohr O1
    rw [if_neg]
    rintro ⟨crs', i, hc', hi, hu2, h0', hnI⟩
    by_cases hxx : xcrs (n lam) crs' = xcrs (n lam) crs
    · have := xcrs_inj _ hxx
      subst this
      apply hnI
      refine ⟨hi, ?_⟩
      rw [← hu2]; exact hu'
    · have hB : xcrs (n lam) crs' ∈ Bset S n N lam crs r :=
        ⟨xcrs_length _ hc', hxx, i, hi, by rw [← hu2]; exact hu'⟩
      exact hE.2 _ hB h0'

end OracleSNARG.PublicLB
end

theorem solution : type_of% @OracleSNARG.PublicLB.chk_accepts_false_statement := @OracleSNARG.PublicLB.chk_accepts_false_statement
