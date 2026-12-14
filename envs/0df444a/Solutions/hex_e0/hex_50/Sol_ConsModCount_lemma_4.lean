-- Prove2me | solution 1 for ConsModCount.lemma_4
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T12:55:09.159263+00:00
-- url     : https://prove2.me/submissions/5bc86dfd-70e7-45ea-91d8-e3cc38c79153

import Definitions.hex_64.hex_c5.Def_ConsModCount_NormalForm

set_option autoImplicit false

open ConsModCount

theorem solution : ¬ (∀ {D : Type} [inst : Fintype D] [inst_1 : DecidableEq D] (m : D → D → D → D)
    (hmin : IsMinority m) (hcons : IsConservativeOp m) {k : ℕ} (A : Fin k → Set D)
    (hA : ∀ i, (A i).Nonempty) (R : Set (Fin k → D)) (hRA : ∀ a ∈ R, ∀ i, a i ∈ A i)
    (hinv : Preserves (ternary m) R),
    ∃ Φ : NFDef D k, Φ.UniquelyDefines A R ∧ (∀ at' ∈ Φ.atoms, at'.WF m) ∧
      (∀ j, (Φ.dom j).ncard ≤ Finset.univ.sup (fun i => (A i).ncard)) ∧
      (∀ at' ∈ Φ.atoms, at'.SetsBounded (Finset.univ.sup (fun i => (A i).ncard))) ∧
      ((∀ i, (A i).ncard = Finset.univ.sup (fun i => (A i).ncard) → IsSI m (A i)) →
        ∀ j, (Φ.dom j).ncard = Finset.univ.sup (fun i => (A i).ncard) → IsSI m (Φ.dom j))) := by
  intro H
  obtain ⟨Φ, hU, _hWF, hdom, _hSB, hSI⟩ :=
    H (D := Unit) (fun _ _ _ => ()) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => Or.inl rfl)
      (k := 0) (fun i => i.elim0) (fun i => i.elim0) (∅ : Set (Fin 0 → Unit))
      (fun _ ha => ha.elim) (fun _ ht => (ht 0).elim)
  have hsup : (Finset.univ.sup (fun i : Fin 0 => ((fun i : Fin 0 => (i.elim0 : Set Unit)) i).ncard))
      = 0 := by
    simp
  obtain ⟨n, dom, atoms⟩ := Φ
  cases n with
  | zero =>
    have h := (hU (fun i => i.elim0) (fun i => i.elim0)).2 (fun h => h) (fun j => j.elim0)
      (fun j => j.elim0)
    apply h
    intro at' _
    cases at' with
    | unary U x => exact x.elim0
    | homGraph A U f x y => exact x.elim0
    | isoGraph A U f x y => exact x.elim0
    | lin C B lab x y z => exact x.elim0
  | succ n =>
    have h1 := hdom 0
    have h2 := hSI (fun i => i.elim0) 0
    rw [hsup] at h1 h2
    have h3 := (h2 (by simpa using h1)).1
    simp only at h1 h3
    omega
