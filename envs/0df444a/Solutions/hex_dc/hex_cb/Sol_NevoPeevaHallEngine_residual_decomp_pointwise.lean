-- Prove2me | solution 1 for NevoPeevaHallEngine.residual_decomp_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:59:00.765289+00:00
-- url     : https://prove2.me/submissions/2533076c-f8e9-46ef-abb1-5e9b8a064aae

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_10.hex_2e.Thm_NevoPeevaHallEngine_indepJoin_eq_internal_or_residual
import Theorems.hex_1a.hex_9a.Thm_NevoPeevaHallEngine_indepJoin_isIndep
import Theorems.hex_d0.hex_01.Thm_NevoPeevaHallEngine_indep_disjoint_neighbor
import Theorems.hex_e3.hex_12.Thm_NevoPeevaHallEngine_neighbor_eq_true_iff
import Theorems.hex_9b.hex_f6.Thm_NevoPeevaHallEngine_z_union_residual_isIndep

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (z W : Fin n → Bool) (hz : IsIndep G z) (hW : IsIndep G W) (v : Fin n) :
    hallContrib G a (internalComplement G z W) v +
      hallContrib G a (fun u => z u || residualPart G z W u) v ≤
    hallContrib G a (indepJoin G z W) v + hallContrib G a z v := by
  let J := internalComplement G z W
  let T := residualPart G z W
  let ZT := fun u => z u || T u
  let JW := indepJoin G z W
  have hJ_sub_z : ∀ u, J u = true → z u = true := by
    intro u hu; simp only [J, internalComplement, Bool.and_eq_true] at hu; exact hu.1
  have hJ_sub_JW : ∀ u, J u = true → JW u = true := by
    intro u hu
    change indepJoin G z W u = true
    rw [indepJoin_eq_internal_or_residual G z W hW u]
    simp [J, hu]
  have hT_sub_JW : ∀ u, T u = true → JW u = true := by
    intro u hu
    change indepJoin G z W u = true
    rw [indepJoin_eq_internal_or_residual G z W hW u]
    simp [T, hu]
  have hT_disj_z : ∀ u, T u = true → z u = false := by
    intro u hu; simp only [T, residualPart, Bool.and_eq_true, Bool.not_eq_true'] at hu; exact hu.1.2
  have hT_disj_Nz : ∀ u, T u = true → neighbor G z u = false := by
    intro u hu; simp only [T, residualPart, Bool.and_eq_true, Bool.not_eq_true'] at hu; exact hu.2
  have hNJ_sub_Nz : neighbor G J v = true → neighbor G z v = true := by
    intro h; obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G J v).mp h
    exact (neighbor_eq_true_iff G z v).mpr ⟨u, hJ_sub_z u hu, ha⟩
  have hNJ_sub_NJW : neighbor G J v = true → neighbor G JW v = true := by
    intro h; obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G J v).mp h
    exact (neighbor_eq_true_iff G JW v).mpr ⟨u, hJ_sub_JW u hu, ha⟩
  have hNT_sub_NJW : neighbor G T v = true → neighbor G JW v = true := by
    intro h; obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G T v).mp h
    exact (neighbor_eq_true_iff G JW v).mpr ⟨u, hT_sub_JW u hu, ha⟩
  have hNZT_iff : neighbor G ZT v = true ↔ neighbor G z v = true ∨ neighbor G T v = true := by
    constructor
    · intro h
      obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G ZT v).mp h
      simp only [ZT, Bool.or_eq_true] at hu
      rcases hu with huz | huT
      · exact Or.inl ((neighbor_eq_true_iff G z v).mpr ⟨u, huz, ha⟩)
      · exact Or.inr ((neighbor_eq_true_iff G T v).mpr ⟨u, huT, ha⟩)
    · rintro (h | h)
      · obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G z v).mp h
        exact (neighbor_eq_true_iff G ZT v).mpr ⟨u, by simp [ZT, hu], ha⟩
      · obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G T v).mp h
        exact (neighbor_eq_true_iff G ZT v).mpr ⟨u, by simp [ZT, hu], ha⟩
  have hJW_indep : IsIndep G JW := indepJoin_isIndep G z W hz hW
  have hZT_indep : IsIndep G ZT := z_union_residual_isIndep G z W hz hW
  change hallContrib G a J v + hallContrib G a ZT v ≤ hallContrib G a JW v + hallContrib G a z v
  unfold hallContrib
  have hJWv : JW v = (J v || T v) := indepJoin_eq_internal_or_residual G z W hW v
  rw [hJWv]
  cases hzv : z v with
  | true =>
      have hTv : T v = false := by
        cases ht : T v with
        | false => rfl
        | true => rw [hT_disj_z v ht] at hzv; cases hzv
      have hZTv : ZT v = true := by simp [ZT, hzv]
      have hNzv : neighbor G z v = false := indep_disjoint_neighbor G z hz v hzv
      have hNJv : neighbor G J v = false := by
        cases h : neighbor G J v with
        | false => rfl
        | true => rw [hNJ_sub_Nz h] at hNzv; cases hNzv
      have hNZTv : neighbor G ZT v = false := indep_disjoint_neighbor G ZT hZT_indep v hZTv
      rw [hTv, hZTv, hNzv, hNJv, hNZTv]
      cases hJv : J v <;> cases neighbor G JW v <;> simp <;> omega
  | false =>
      have hJv : J v = false := by
        cases hj : J v with
        | false => rfl
        | true => rw [hJ_sub_z v hj] at hzv; cases hzv
      have hZTv : ZT v = T v := by simp [ZT, hzv]
      rw [hJv, hZTv]
      cases hTv : T v with
      | true =>
          have hNzv : neighbor G z v = false := hT_disj_Nz v hTv
          have hNJv : neighbor G J v = false := by
            cases h : neighbor G J v with
            | false => rfl
            | true => rw [hNJ_sub_Nz h] at hNzv; cases hNzv
          have hJW_true : JW v = true := by rw [hJWv, hTv]; simp
          have hNJWv : neighbor G JW v = false := indep_disjoint_neighbor G JW hJW_indep v hJW_true
          have hNZTv : neighbor G ZT v = false := indep_disjoint_neighbor G ZT hZT_indep v (by simp [ZT, hTv])
          rw [hNzv, hNJv, hNJWv, hNZTv]; simp
      | false =>
          cases hNJv : neighbor G J v with
          | true =>
              have hNzv : neighbor G z v = true := hNJ_sub_Nz hNJv
              have hNJWv : neighbor G JW v = true := hNJ_sub_NJW hNJv
              have hNZTv : neighbor G ZT v = true := hNZT_iff.mpr (Or.inl hNzv)
              rw [hNzv, hNJWv, hNZTv]; simp
          | false =>
              cases hNzv : neighbor G z v with
              | true =>
                  have hNZTv : neighbor G ZT v = true := hNZT_iff.mpr (Or.inl hNzv)
                  rw [hNZTv]
                  cases neighbor G JW v <;> simp <;> omega
              | false =>
                  cases hNTv : neighbor G T v with
                  | true =>
                      have hNJWv : neighbor G JW v = true := hNT_sub_NJW hNTv
                      have hNZTv : neighbor G ZT v = true := hNZT_iff.mpr (Or.inr hNTv)
                      rw [hNJWv, hNZTv]; simp
                  | false =>
                      have hNZTv : neighbor G ZT v = false := by
                        cases h : neighbor G ZT v with
                        | false => rfl
                        | true =>
                            rcases hNZT_iff.mp h with h1 | h2
                            · rw [hNzv] at h1; cases h1
                            · rw [hNTv] at h2; cases h2
                      rw [hNZTv]
                      cases neighbor G JW v <;> simp <;> omega
