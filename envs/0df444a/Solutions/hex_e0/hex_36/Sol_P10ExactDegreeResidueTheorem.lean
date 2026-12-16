-- Prove2me | solution 1 for P10ExactDegreeResidueTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T22:27:50.050252+00:00
-- url     : https://prove2.me/submissions/4d262ae8-0c36-4e6b-9a52-1add8383df0d

import Theorems.hex_20.hex_16.Thm_P10SparseModuloSeparationTheorem

@[expose] public section

open Finset

/-- Under a low-degree sparsity bound, bounded modular residue sums detect
whether an exact-degree layer of a Boolean ANF support is nonempty. -/
theorem solution {n : ℕ} (A : SparseBDD.Support n) (d δ S : ℕ)
    (hδ : δ ≤ d) (hcard : (A.filter fun T => T.card ≤ d).card ≤ S) :
    (A.filter (fun T => T.card = δ)).Nonempty ↔
      ∃ p : ℕ, 1 ≤ p ∧ p ≤ SparseBDD.cap n S ∧
        ∃ r : ZMod p,
          (∑ T ∈ A.filter (fun T => T.card = δ),
            if (SparseBDD.code T : ZMod p) = r then (1 : SparseBDD.F) else 0) ≠ 0 := by
  let B := A.filter (fun T => T.card = δ)
  have hsubset : B ⊆ A.filter (fun T => T.card ≤ d) := by
    intro T hT
    have hm := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2 ▸ hδ⟩
  have hBcard : B.card ≤ S := (Finset.card_le_card hsubset).trans hcard
  constructor
  · intro hne
    obtain ⟨p, hp, hpCap, hinj⟩ := P10SparseModuloSeparationTheorem n S B hBcard
    obtain ⟨T, hT⟩ := hne
    refine ⟨p, hp, hpCap, (SparseBDD.code T : ZMod p), ?_⟩
    have hsum : (∑ U ∈ B,
        if (SparseBDD.code U : ZMod p) = (SparseBDD.code T : ZMod p)
          then (1 : SparseBDD.F) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem T hT]
      · simp
      · intro U hU hne
        have hcodes : (SparseBDD.code U : ZMod p) ≠ (SparseBDD.code T : ZMod p) := by
          intro heq
          exact hne (hinj hU hT heq)
        simp [hcodes]
    simpa only [B, hsum] using (one_ne_zero : (1 : SparseBDD.F) ≠ 0)
  · rintro ⟨p, hp, hpCap, r, hnonzero⟩
    by_contra hne
    have hempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    apply hnonzero
    change (∑ T ∈ B,
      if (SparseBDD.code T : ZMod p) = r then (1 : SparseBDD.F) else 0) = 0
    simp [hempty]

#print axioms solution
