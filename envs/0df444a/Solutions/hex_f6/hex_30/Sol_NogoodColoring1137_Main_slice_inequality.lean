-- Prove2me | solution 1 for NogoodColoring1137.Main.slice_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:26.840844+00:00
-- url     : https://prove2.me/submissions/38031c99-319c-4dfc-84f8-b4417fe5bc2c

import Definitions.hex_09.hex_a7.Def_NogoodColoring1137_Main_Codes

open NogoodColoring1137.Main

private noncomputable def a179_combin_missing {n : ℕ} {d : Fin n → ℕ}
    (ell : ℕ) (W : Table d) (T : Finset (Fin n)) : ℕ :=
  if T.card < ell ∧ (W T).isNone then 1 else 0

private theorem a179_combin_potential_sum {n : ℕ} {d : Fin n → ℕ}
    (ell : ℕ) (U : Finset (Fin n)) (W : Table d) :
    Potential ell U W = ∑ T ∈ U.powerset, a179_combin_missing ell W T := by
  classical
  simp [Potential, a179_combin_missing]

private theorem a179_combin_slice_pair {n : ℕ} {d : Fin n → ℕ}
    {ell : ℕ} {U : Finset (Fin n)} {W : Table d} (v : U)
    (hd : 2 ≤ d v.val) (hc : CompleteAt ell U W)
    (T : Finset (Fin n)) (hTU : T ⊆ U.erase v.val) :
    (∑ b : Fin (d v.val), a179_combin_missing ell (SliceTable v.val b W) T) ≤
      (d v.val - 1) * (a179_combin_missing ell W T +
        a179_combin_missing ell W (insert v.val T)) := by
  classical
  have hvT : v.val ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
  by_cases hT : T.card < ell
  · cases hWT : W T with
    | some s =>
      simp [a179_combin_missing, SliceTable, hvT, hWT]
    | none =>
      cases hWI : W (insert v.val T) with
      | none =>
        have hiU : insert v.val T ⊆ U :=
          Finset.insert_subset v.property (hTU.trans (Finset.erase_subset _ _))
        have hi : (insert v.val T).card < ell := by
          have hcard : (insert v.val T).card = T.card + 1 := Finset.card_insert_of_notMem hvT
          by_contra hh
          have heq : (insert v.val T).card = ell := by omega
          have hsome := hc (insert v.val T) hiU heq
          simp [hWI] at hsome
        have hi' : T.card + 1 < ell := by simpa [Finset.card_insert_of_notMem hvT] using hi
        simp [a179_combin_missing, SliceTable, hvT, hWT, hWI, hT, hi']
        omega
      | some s =>
        have hslice (b : Fin (d v.val)) :
            a179_combin_missing ell (SliceTable v.val b W) T =
              if b = s ⟨v.val, by simp⟩ then 0 else 1 := by
          by_cases hb : s ⟨v.val, by simp⟩ = b
          · simp [a179_combin_missing, SliceTable, hvT, hWT, hWI, hT, hb]
          · simp [a179_combin_missing, SliceTable, hvT, hWT, hWI, hT, hb, Ne.symm hb]
        simp_rw [hslice]
        simp [a179_combin_missing, hWT, hWI, hT, Finset.sum_ite, Finset.filter_ne']
  · simp [a179_combin_missing, hT]

private theorem a179_combin_slice_sum {n : ℕ} {d : Fin n → ℕ}
    {ell : ℕ} {U : Finset (Fin n)} {W : Table d} (v : U)
    (hd : 2 ≤ d v.val) (hc : CompleteAt ell U W) :
    (∑ b : Fin (d v.val), Potential ell (U.erase v.val) (SliceTable v.val b W)) ≤
      (d v.val - 1) * Potential ell U W := by
  classical
  calc
    _ = ∑ T ∈ (U.erase v.val).powerset,
        ∑ b : Fin (d v.val), a179_combin_missing ell (SliceTable v.val b W) T := by
      simp_rw [a179_combin_potential_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ T ∈ (U.erase v.val).powerset,
        (d v.val - 1) * (a179_combin_missing ell W T +
          a179_combin_missing ell W (insert v.val T)) := by
      apply Finset.sum_le_sum
      intro T hT
      exact a179_combin_slice_pair v hd hc T (Finset.mem_powerset.mp hT)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, a179_combin_potential_sum,
        ← Finset.sum_powerset_insert (Finset.notMem_erase _ _) (a179_combin_missing ell W),
        Finset.insert_erase v.property]

theorem solution {n : ℕ} (d : Fin n → ℕ) (hd : ∀ v, 2 ≤ d v)
    (ell : ℕ) (hell : 1 ≤ ell ∧ ell ≤ n)
    (U : Finset (Fin n)) (W : Table d) (v : U)
    (hvalid : TableValid ell U W) (hcomplete : CompleteAt ell U W) :
    (∑ b : Fin (d v.val), Potential ell (U.erase v.val) (SliceTable v.val b W)) ≤
      (d v.val - 1) * Potential ell U W ∧
    ∀ mu : Fin (d v.val),
      (∀ b, Potential ell (U.erase v.val) (SliceTable v.val mu W) ≤
        Potential ell (U.erase v.val) (SliceTable v.val b W)) →
      (Potential ell (U.erase v.val) (SliceTable v.val mu W) : ℝ) ≤
        ((d v.val : ℝ)-1) / d v.val * Potential ell U W ∧
      ((d v.val : ℝ)-1) / d v.val * Potential ell U W ≤
        ((Sigma d : ℝ)-1) / Sigma d * Potential ell U W := by
  classical
  have hsum := a179_combin_slice_sum v (hd v.val) hcomplete
  refine ⟨hsum, ?_⟩
  intro mu hmin
  have hnat : d v.val * Potential ell (U.erase v.val) (SliceTable v.val mu W) ≤
      (d v.val - 1) * Potential ell U W := by
    calc
      _ ≤ ∑ b : Fin (d v.val), Potential ell (U.erase v.val) (SliceTable v.val b W) := by
        simpa using Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin (d v.val)))) => hmin b)
      _ ≤ _ := hsum
  have hdpos : 0 < (d v.val : ℝ) := by exact_mod_cast (by have := hd v.val; omega : 0 < d v.val)
  have hreal : (d v.val : ℝ) * Potential ell (U.erase v.val) (SliceTable v.val mu W) ≤
      ((d v.val : ℝ) - 1) * Potential ell U W := by
    have hcast : ((d v.val * Potential ell (U.erase v.val) (SliceTable v.val mu W) : ℕ) : ℝ) ≤
        (((d v.val - 1) * Potential ell U W : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdone : 1 ≤ d v.val := by have := hd v.val; omega
    simpa only [Nat.cast_mul, Nat.cast_sub hdone, Nat.cast_one] using hcast
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hdpos).mpr
    nlinarith
  · have hds : d v.val ≤ Sigma d := Finset.le_sup (f := d) (Finset.mem_univ v.val)
    have hdsR : (d v.val : ℝ) ≤ Sigma d := by exact_mod_cast hds
    have hspos : 0 < (Sigma d : ℝ) := lt_of_lt_of_le hdpos hdsR
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (div_le_div_iff₀ hdpos hspos).mpr
    nlinarith
