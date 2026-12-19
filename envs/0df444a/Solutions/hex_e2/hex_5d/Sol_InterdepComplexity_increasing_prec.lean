-- Prove2me | solution 1 for InterdepComplexity.increasing_prec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:37:11.022464+00:00
-- url     : https://prove2.me/submissions/4c61ef86-88ab-42ee-aa83-96bcbf9f8894

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity.IncPrec

open InterdepComplexity

lemma j0 {k : ℕ} (i : Fin 2) (t : Fin k) (r : Others 2 k i) : join i t r i = t := by
  simp [join]

lemma j1 {k : ℕ} (t : Fin k) (r : Others 2 k 0) : join (0 : Fin 2) t r 1 = r ⟨1, by decide⟩ := by
  simp [join]

lemma j2 {k : ℕ} (t : Fin k) (r : Others 2 k 1) : join (1 : Fin 2) t r 0 = r ⟨0, by decide⟩ := by
  simp [join]

lemma prof_ext {k : ℕ} {a b : Profile 2 k} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext j; fin_cases j
  · exact h0
  · exact h1

lemma lt_of_ord {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    (i : Fin 2) (r : Others 2 k i) (t t' : Fin k) (h : valueOrders v i r t t') : t < t' := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h' | h'
  · exact absurd h (not_lt.mpr (hv i r t' t h').le)
  · subst h'; exact lt_irrefl _ h

lemma arc_imp {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    {a b : Profile 2 k} (h : arc (valueOrders v) a b) :
    (a 0 < b 0 ∧ a 1 = b 1) ∨ (a 0 = b 0 ∧ b 1 < a 1) := by
  rcases h with ⟨r, t, t', hs, rfl, rfl⟩ | ⟨r, t, t', hs, rfl, rfl⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [j0, j0]; exact lt_of_ord v hv 0 r t t' hs
    · rw [j1, j1]
  · right
    refine ⟨?_, ?_⟩
    · rw [j2, j2]
    · rw [j0, j0]; exact lt_of_ord v hv 1 r t t' hs

lemma arc0 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    {a b : Profile 2 k} (h0 : a 0 < b 0) (h1 : a 1 = b 1) : arc (valueOrders v) a b := by
  left
  refine ⟨others a 0, a 0, b 0, hv 0 _ _ _ h0, ?_, ?_⟩
  · apply prof_ext
    · rw [j0]
    · rw [j1]; rfl
  · apply prof_ext
    · rw [j0]
    · rw [j1, ← h1]; rfl

lemma arc1 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    {a b : Profile 2 k} (h0 : a 0 = b 0) (h1 : b 1 < a 1) : arc (valueOrders v) a b := by
  right
  refine ⟨others a 1, b 1, a 1, hv 1 _ _ _ h1, ?_, ?_⟩
  · apply prof_ext
    · rw [j2]; rfl
    · rw [j0]
  · apply prof_ext
    · rw [j2, ← h0]; rfl
    · rw [j0]

theorem _root_.solution {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ (i : Fin 2) (r : Others 2 k i) (t t' : Fin k), t < t' →
      v i (join i t r) < v i (join i t' r))
    (a b : Profile 2 k) :
    Prec (valueOrders v) a b ↔ a ≠ b ∧ a 0 ≤ b 0 ∧ b 1 ≤ a 1 := by
  constructor
  · rintro ⟨h, hab⟩
    refine ⟨hab, ?_⟩
    have : a 0 ≤ b 0 ∧ b 1 ≤ a 1 := by
      clear hab
      induction h with
      | single h =>
        rcases arc_imp v hv h with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨h0.le, h1.symm.le⟩
        · exact ⟨h0.le, h1.le⟩
      | @tail x y _ h2 ih =>
        rcases arc_imp v hv h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨ih.1.trans h0.le, h1 ▸ ih.2⟩
        · exact ⟨ih.1.trans h0.le, h1.le.trans ih.2⟩
    exact this
  · rintro ⟨hab, h0, h1⟩
    refine ⟨?_, hab⟩
    rcases h0.lt_or_eq with h0 | h0
    · let c : Profile 2 k := ![b 0, a 1]
      have hc0 : c 0 = b 0 := rfl
      have hc1 : c 1 = a 1 := rfl
      have hac : arc (valueOrders v) a c := arc0 v hv (by rw [hc0]; exact h0) hc1.symm
      rcases h1.lt_or_eq with h1 | h1
      · exact Relation.TransGen.tail (Relation.TransGen.single hac)
          (arc1 v hv hc0 (by rw [hc1]; exact h1))
      · have : c = b := prof_ext hc0 (by rw [hc1, h1])
        rw [← this]; exact Relation.TransGen.single hac
    · rcases h1.lt_or_eq with h1 | h1
      · exact Relation.TransGen.single (arc1 v hv h0 h1)
      · exact absurd (prof_ext h0 h1.symm) hab

end InterdepComplexity.IncPrec
