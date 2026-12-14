-- Prove2me | solution 1 for AdvFaultPCP.claim_3_10
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:24.465604+00:00
-- url     : https://prove2.me/submissions/443f3255-3c8b-47c6-9307-95894cce600b

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

open AdvFaultPCP

theorem solution (u n : ℕ) (lam : ℝ) (hlam : 0 < lam) (E : Finset (Fin u → Fin n))
    (hE : (E.card : ℝ) < lam ^ u) : Sset lam ∅ E u = ∅ := by
  classical
  -- Fix the coordinates not yet processed.
  let slice (k : ℕ) (x : Fin u → Fin n) :=
    E.filter (fun z => ∀ i : Fin u, k ≤ i.val → z i = x i)
  have lower (k : ℕ) (hk : k ≤ u) (x : Fin u → Fin n) (hx : x ∈ Sset lam ∅ E k) :
      lam ^ k ≤ ((slice k x).card : ℝ) := by
    induction k generalizing x with
    | zero =>
      rw [Sset] at hx
      have hpos : 1 ≤ (slice 0 x).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, fun _ _ => rfl⟩⟩
      rw [pow_zero]
      exact_mod_cast hpos
    | succ k ih =>
      have hku : k < u := hk
      let d : Fin u := ⟨k, hku⟩
      let T := Sset lam ∅ E k ∩ line (n := fun _ => n) d x
      rw [Sset, dif_pos hku, Finset.mem_filter] at hx
      have hT : lam ≤ (T.card : ℝ) := hx.2.resolve_right (by simp)
      have off (y : Fin u → Fin n) (hy : y ∈ T) (i : Fin u) (hi : i ≠ d) :
          y i = x i := by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        exact Function.update_of_ne hi a x
      have disj : (T : Set (Fin u → Fin n)).PairwiseDisjoint (slice k) := by
        intro y hy z hz hne
        refine Finset.disjoint_left.mpr fun w hwy hwz => hne ?_
        funext i
        by_cases hi : i = d
        · subst i
          exact ((Finset.mem_filter.mp hwy).2 d le_rfl).symm.trans
            ((Finset.mem_filter.mp hwz).2 d le_rfl)
        · exact (off y hy i hi).trans (off z hz i hi).symm
      have sub : T.biUnion (slice k) ⊆ slice (k + 1) x := by
        intro w hw
        obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨hwE, hw'⟩ := Finset.mem_filter.mp hwy
        refine Finset.mem_filter.mpr ⟨hwE, fun i hi => ?_⟩
        exact (hw' i (Nat.le_of_succ_le hi)).trans (off y hy i (ne_of_gt (show d < i from hi)))
      calc
        lam ^ (k + 1) = lam * lam ^ k := pow_succ' _ _
        _ ≤ (T.card : ℝ) * lam ^ k := mul_le_mul_of_nonneg_right hT (pow_nonneg hlam.le _)
        _ = ∑ _y ∈ T, lam ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, ((slice k y).card : ℝ) :=
          Finset.sum_le_sum fun y hy => ih hku.le y (Finset.mem_inter.mp hy).1
        _ = ((T.biUnion (slice k)).card : ℝ) := by rw [Finset.card_biUnion disj, Nat.cast_sum]
        _ ≤ ((slice (k + 1) x).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card sub)
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have sub : slice u x ⊆ E := Finset.filter_subset _ _
  exact hE.not_ge ((lower u le_rfl x hx).trans (Nat.cast_le.mpr (Finset.card_le_card sub)))
