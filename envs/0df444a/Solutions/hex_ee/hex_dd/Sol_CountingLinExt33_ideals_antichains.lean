-- Prove2me | solution 1 for CountingLinExt33.ideals_antichains
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:01:31.656376+00:00
-- url     : https://prove2.me/submissions/2c50934e-595a-4566-8919-6077c9b79f11

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

private noncomputable def downClosure {n : ℕ} (P : PartialOrder (Fin n))
    (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ a ∈ A, P.le x a)

private theorem mem_downClosure {n : ℕ} (P : PartialOrder (Fin n)) (A : Finset (Fin n))
    (x : Fin n) : x ∈ downClosure P A ↔ ∃ a ∈ A, P.le x a := by
  classical
  simp [downClosure]

private theorem mem_maxElems {n : ℕ} (P : PartialOrder (Fin n)) (I : Finset (Fin n))
    (x : Fin n) : x ∈ maxElems P I ↔ x ∈ I ∧ ∀ y ∈ I, ¬ P.lt x y := by
  classical
  simp [maxElems]

private theorem recover_ideal {n : ℕ} (P : PartialOrder (Fin n))
    (I : Finset (Fin n)) (hI : IdealOn P Finset.univ I) :
    downClosure P (maxElems P I) = I := by
  classical
  ext x
  rw [mem_downClosure]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hyI := ((mem_maxElems P I y).1 hy).1
    rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
    · exact hI.2 y hyI x (Finset.mem_univ x) hlt
    · exact hyI
  · intro hx
    let : PartialOrder (Fin n) := P
    obtain ⟨y, hxy, hy, hmax⟩ := I.exists_le_maximal hx
    refine ⟨y, (mem_maxElems P I y).2 ⟨hy, ?_⟩, hxy⟩
    intro z hz hyz
    exact ((P.lt_iff_le_not_ge y z).1 hyz).2 (hmax hz ((P.lt_iff_le_not_ge y z).1 hyz).1)

private theorem recover_antichain {n : ℕ} (P : PartialOrder (Fin n))
    (A : Finset (Fin n)) (hA : Antichain P A) :
    maxElems P (downClosure P A) = A := by
  classical
  let : PartialOrder (Fin n) := P
  ext x
  rw [mem_maxElems]
  constructor
  · rintro ⟨hx, hmax⟩
    obtain ⟨a, ha, hxa⟩ := (mem_downClosure P A x).1 hx
    rcases lt_or_eq_of_le hxa with hlt | rfl
    · exact (hmax a ((mem_downClosure P A a).2 ⟨a, ha, le_rfl⟩) hlt).elim
    · exact ha
  · intro hx
    refine ⟨(mem_downClosure P A x).2 ⟨x, hx, le_rfl⟩, ?_⟩
    intro y hy hxy
    obtain ⟨a, ha, hya⟩ := (mem_downClosure P A y).1 hy
    exact hA x hx a ha (lt_of_lt_of_le hxy hya)

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) :
    Set.BijOn (maxElems P) {I | IdealOn P Finset.univ I} {A | Antichain P A} ∧
    ∀ A : Finset (Fin n),
      Antichain P A ↔ ∀ u ∈ A, ∀ v ∈ A, ¬ (comparability P).Adj u v := by
  classical
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro I _ u hu v hv huv
      exact ((mem_maxElems P I u).1 hu).2 v ((mem_maxElems P I v).1 hv).1 huv
    · intro I hI J hJ h
      rw [← recover_ideal P I hI, ← recover_ideal P J hJ, h]
    · intro A hA
      refine ⟨downClosure P A, ⟨Finset.subset_univ _, ?_⟩, recover_antichain P A hA⟩
      intro y hy x _ hxy
      let : PartialOrder (Fin n) := P
      obtain ⟨a, ha, hya⟩ := (mem_downClosure P A y).1 hy
      exact (mem_downClosure P A x).2 ⟨a, ha, le_trans (le_of_lt hxy) hya⟩
  · intro A
    constructor
    · intro h u hu v hv hadj
      exact hadj.elim (h u hu v hv) (h v hv u hu)
    · intro h u hu v hv huv
      exact h u hu v hv (Or.inl huv)
