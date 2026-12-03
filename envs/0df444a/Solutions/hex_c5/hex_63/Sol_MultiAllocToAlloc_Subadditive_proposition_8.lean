-- Prove2me | solution 1 for MultiAllocToAlloc.Subadditive.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:25.709506+00:00
-- url     : https://prove2.me/submissions/7b06e60d-e4e9-4cdb-bae5-5989b27e48ca

import Mathlib
import Definitions.hex_75.hex_34.Def_MultiAllocToAlloc_Subadditive_Valuation
import Definitions.hex_05.hex_81.Def_MultiAllocToAlloc_Subadditive_PickingGame

set_option autoImplicit false

open MultiAllocToAlloc.Subadditive

namespace RootPicking

private noncomputable def P {m : ℕ} (v : Finset (Fin m) → ℝ)
    (R H : Finset (Fin m)) : ℝ :=
  FairShares.gameVal v (0 : Fin 2) (seqP R.card) R H

private noncomputable def Q {m : ℕ} (v : Finset (Fin m) → ℝ)
    (R H : Finset (Fin m)) : ℝ :=
  FairShares.gameVal v (0 : Fin 2) (seqQ R.card) R H

private lemma seqP_succ (n : ℕ) : seqP (n + 1) = 0 :: seqQ n := by
  unfold seqP seqQ
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.zero_mod, ite_true]
  congr 1
  apply List.map_congr_left
  intro r hr
  change (if (r + 1) % 2 = 0 then (0 : Fin 2) else 1) =
    (if r % 2 = 0 then 1 else 0)
  split_ifs <;> omega

private lemma seqQ_succ (n : ℕ) : seqQ (n + 1) = 1 :: seqP n := by
  unfold seqQ seqP
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.zero_mod, ite_true]
  congr 1
  apply List.map_congr_left
  intro r hr
  change (if (r + 1) % 2 = 0 then (1 : Fin 2) else 0) =
    (if r % 2 = 0 then 0 else 1)
  split_ifs <;> omega

@[simp] private lemma P_empty {m : ℕ} (v : Finset (Fin m) → ℝ)
    (H : Finset (Fin m)) : P v ∅ H = v H := by
  simp [P, seqP, FairShares.gameVal]

@[simp] private lemma Q_empty {m : ℕ} (v : Finset (Fin m) → ℝ)
    (H : Finset (Fin m)) : Q v ∅ H = v H := by
  simp [Q, seqQ, FairShares.gameVal]

@[simp] private lemma P_singleton {m : ℕ} (v : Finset (Fin m) → ℝ)
    (e : Fin m) (H : Finset (Fin m)) : P v {e} H = v (insert e H) := by
  simp [P, seqP, FairShares.gameVal]

@[simp] private lemma Q_singleton {m : ℕ} (v : Finset (Fin m) → ℝ)
    (e : Fin m) (H : Finset (Fin m)) : Q v {e} H = v H := by
  simp [Q, seqQ, FairShares.gameVal]

private lemma P_step {m : ℕ} (v : Finset (Fin m) → ℝ)
    (R : Finset (Fin m)) (hR : R.Nonempty) (H : Finset (Fin m)) :
    P v R H = R.sup' hR (fun e => Q v (R.erase e) (insert e H)) := by
  have hcard : R.card = (R.card - 1) + 1 := by
    have := Finset.card_pos.mpr hR
    omega
  unfold P
  rw [hcard, seqP_succ]
  rw [FairShares.gameVal, dif_pos hR, if_pos rfl]
  apply Finset.sup'_congr hR rfl
  intro e he
  unfold Q
  rw [Finset.card_erase_of_mem he]

private lemma Q_step {m : ℕ} (v : Finset (Fin m) → ℝ)
    (R : Finset (Fin m)) (hR : R.Nonempty) (H : Finset (Fin m)) :
    Q v R H = R.inf' hR (fun e => P v (R.erase e) H) := by
  have hcard : R.card = (R.card - 1) + 1 := by
    have := Finset.card_pos.mpr hR
    omega
  unfold Q
  rw [hcard, seqQ_succ]
  rw [FairShares.gameVal, dif_pos hR,
    if_neg (by decide : (1 : Fin 2) ≠ 0)]
  apply Finset.inf'_congr hR rfl
  intro e he
  unfold P
  rw [Finset.card_erase_of_mem he]

private theorem comparisons {m : ℕ} (v : Finset (Fin m) → ℝ)
    (hmono : IsMonotone v) :
    ∀ R H : Finset (Fin m),
      Q v R H ≤ P v R H ∧
      (∀ e ∈ R, P v R H ≤ P v (R.erase e) (insert e H)) ∧
      (∀ e ∈ R, Q v R H ≤ Q v (R.erase e) (insert e H)) := by
  intro R
  refine Finset.strongInductionOn R ?_
  intro R ih H
  by_cases hR0 : R = ∅
  · subst R
    simp
  have hR : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
  have singleton_of_erase_empty (e : Fin m) (he : e ∈ R)
      (he0 : ¬(R.erase e).Nonempty) : R = {e} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨he, ?_⟩
    intro x hx
    by_contra hxe
    exact he0 ⟨x, Finset.mem_erase.mpr ⟨hxe, hx⟩⟩
  have hQ : ∀ e ∈ R, Q v R H ≤ Q v (R.erase e) (insert e H) := by
    intro e he
    by_cases hRe : (R.erase e).Nonempty
    · rw [Q_step v (R.erase e) hRe (insert e H)]
      apply (Finset.le_inf'_iff hRe _).mpr
      intro x hx
      have hxR : x ∈ R := (Finset.mem_erase.mp hx).2
      have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
      have heRx : e ∈ R.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxe, he⟩
      have hsmall := (ih (R.erase x) (Finset.erase_ssubset hxR) H).2.1 e heRx
      calc
        Q v R H ≤ P v (R.erase x) H := by
          rw [Q_step v R hR H]
          exact Finset.inf'_le _ hxR
        _ ≤ P v ((R.erase x).erase e) (insert e H) := hsmall
        _ = P v ((R.erase e).erase x) (insert e H) := by
          rw [Finset.erase_right_comm]
    · have hsingle := singleton_of_erase_empty e he hRe
      simpa [hsingle] using hmono H (insert e H) (Finset.subset_insert e H)
  have hP : ∀ e ∈ R, P v R H ≤ P v (R.erase e) (insert e H) := by
    intro e he
    by_cases hRe : (R.erase e).Nonempty
    · rw [P_step v R hR H]
      apply (Finset.sup'_le_iff hR _).mpr
      intro x hx
      by_cases hxe : x = e
      · subst x
        exact (ih (R.erase e) (Finset.erase_ssubset he) (insert e H)).1
      · have heRx : e ∈ R.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxe, he⟩
        have hxRe : x ∈ R.erase e := Finset.mem_erase.mpr ⟨hxe, hx⟩
        have hsmall :=
          (ih (R.erase x) (Finset.erase_ssubset hx) (insert x H)).2.2 e heRx
        calc
          Q v (R.erase x) (insert x H) ≤
              Q v ((R.erase x).erase e) (insert e (insert x H)) := hsmall
          _ = Q v ((R.erase e).erase x) (insert x (insert e H)) := by
            rw [Finset.erase_right_comm, Finset.insert_comm]
          _ ≤ P v (R.erase e) (insert e H) := by
            rw [P_step v (R.erase e) hRe (insert e H)]
            exact Finset.le_sup'
              (fun y : Fin m => Q v ((R.erase e).erase y) (insert y (insert e H))) hxRe
    · have hsingle := singleton_of_erase_empty e he hRe
      simp [hsingle]
  obtain ⟨e, he⟩ := hR
  refine ⟨?_, hP, hQ⟩
  calc
    Q v R H ≤ Q v (R.erase e) (insert e H) := hQ e he
    _ ≤ P v R H := by
      rw [P_step v R ⟨e, he⟩ H]
      exact Finset.le_sup' (fun y : Fin m => Q v (R.erase y) (insert y H)) he

end RootPicking

theorem solution {m : ℕ} (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (hnorm : IsNormalized v) (hmono : IsMonotone v) :
    omegaQ v M ≤ omegaP v M := by
  exact (RootPicking.comparisons v hmono M ∅).1
