-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P54.skewTableaux_chambers
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T15:47:17.018182+00:00
-- url     : https://prove2.me/submissions/5ea48ca2-5bba-43b5-ae61-4d66f2687440

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_27.hex_e2.Def_QAlgorithms_Papers_Independent_Intake100_P54

noncomputable section

open QAlgorithms.Papers.Independent.Intake100.P54

section SKAux

variable {n : ℕ} (S : PlacedSkewShape n)

lemma sk_row_eq (i : Fin n) : S.drawing.row i = ((S.cell i).1 : ℝ) := rfl
lemma sk_col_eq (i : Fin n) : S.drawing.column i = (S.shift : ℝ) + ((S.cell i).2 : ℝ) := rfl

lemma sk_content_eq (i : Fin n) :
    drawingContent S.drawing i = (S.shift : ℝ) + ((S.cell i).2 : ℝ) - ((S.cell i).1 : ℝ) := by
  unfold drawingContent; rw [sk_row_eq, sk_col_eq]

lemma sk_gamma_eq (i : Fin n) : ((S.gamma i : ℤ) : ℝ) = drawingContent S.drawing i := by
  rw [sk_content_eq]
  simp [PlacedSkewShape.gamma, QAlgorithms.Papers.Independent.Renew46.P26.boxContent]
  ring

lemma sk_mem_skew (i : Fin n) : S.cell i ∈ S.outer.cells \ S.inner.cells := by
  rw [← S.cells_eq]; simp

lemma sk_exists_cell {a b : Fin n} {x y : ℕ} (h1 : (S.cell a).1 ≤ x) (h2 : (S.cell a).2 ≤ y)
    (h3 : x ≤ (S.cell b).1) (h4 : y ≤ (S.cell b).2) : ∃ k, S.cell k = (x, y) := by
  have ha := sk_mem_skew S a
  have hb := sk_mem_skew S b
  rw [Finset.mem_sdiff] at ha hb
  have hout : (x, y) ∈ S.outer.cells := by
    have := S.outer.up_left_mem h3 h4 (by simpa using hb.1)
    simpa using this
  have hin : (x, y) ∉ S.inner.cells := by
    intro hxy
    apply ha.2
    have := S.inner.up_left_mem h1 h2 (by simpa using hxy)
    simpa using this
  have : (x, y) ∈ Finset.univ.image S.cell := by
    rw [S.cells_eq, Finset.mem_sdiff]; exact ⟨hout, hin⟩
  simpa using this

lemma sk_idx_lt_of_content_lt {i j : Fin n}
    (h : drawingContent S.drawing i < drawingContent S.drawing j) : i < j := by
  by_contra hji
  rcases lt_or_eq_of_le (not_lt.mp hji) with hlt | heq
  · have := (S.numbered j i hlt).1
    exact absurd this (not_le.mpr h)
  · subst heq; exact lt_irrefl _ h


lemma sk_rcs_lt {p : Equiv.Perm (Fin n)} (hp : RowColumnStandard S.drawing p) :
    ∀ (m : ℕ) (a b : Fin n),
      ((S.cell b).1 - (S.cell a).1) + ((S.cell b).2 - (S.cell a).2) = m →
      (S.cell a).1 ≤ (S.cell b).1 → (S.cell a).2 ≤ (S.cell b).2 → a ≠ b → p a < p b := by
  intro m
  induction m with
  | zero =>
    intro a b hm h1 h2 hab
    exfalso; apply hab; apply S.cell.injective
    exact Prod.ext (by omega) (by omega)
  | succ m ih =>
    intro a b hm h1 h2 hab
    by_cases hr : (S.cell a).1 < (S.cell b).1
    · obtain ⟨k, hk⟩ := sk_exists_cell S (a := a) (b := b) (x := (S.cell a).1 + 1)
        (y := (S.cell a).2) (by omega) le_rfl (by omega) h2
      have hak : p a < p k := by
        apply (hp a k).2
        refine ⟨?_, ?_⟩ <;> simp [sk_col_eq, sk_row_eq, hk]
      by_cases hkb : k = b
      · subst hkb; exact hak
      · refine hak.trans (ih k b ?_ ?_ ?_ hkb) <;> rw [hk] <;> simp <;> omega
    · have hc : (S.cell a).2 < (S.cell b).2 := by
        by_contra hc
        apply hab; apply S.cell.injective; exact Prod.ext (by omega) (by omega)
      obtain ⟨k, hk⟩ := sk_exists_cell S (a := a) (b := b) (x := (S.cell a).1)
        (y := (S.cell a).2 + 1) le_rfl (by omega) h1 (by omega)
      have hak : p a < p k := by
        apply (hp a k).1
        refine ⟨?_, ?_⟩ <;> simp [sk_col_eq, sk_row_eq, hk]
      by_cases hkb : k = b
      · subst hkb; exact hak
      · refine hak.trans (ih k b ?_ ?_ ?_ hkb) <;> rw [hk] <;> simp <;> omega

lemma sk_rcs_region {p : Equiv.Perm (Fin n)} (hp : RowColumnStandard S.drawing p) :
    p ∈ aRegion (fun i => (S.gamma i : ℝ)) S.J := by
  constructor
  · ext a
    simp only [Set.mem_inter_iff, aInversions, aZeroRoots, aPairing, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hinv hzero
    rw [sk_gamma_eq, sk_gamma_eq] at hzero
    have hnum := S.numbered a.val.1 a.val.2 a.2
    have hrow := hnum.2 (by change drawingContent S.drawing _ = drawingContent S.drawing _; linarith)
    change S.drawing.row _ < S.drawing.row _ at hrow
    rw [sk_content_eq, sk_content_eq] at hzero
    rw [sk_row_eq, sk_row_eq] at hrow
    have h1 : (S.cell a.val.1).1 < (S.cell a.val.2).1 := by exact_mod_cast hrow
    have h2 : (S.cell a.val.1).2 < (S.cell a.val.2).2 := by
      have : ((S.cell a.val.1).2 : ℝ) < (S.cell a.val.2).2 := by linarith
      exact_mod_cast this
    have := sk_rcs_lt S hp _ a.val.1 a.val.2 rfl h1.le h2.le (ne_of_lt a.2)
    exact absurd hinv (not_lt.mpr this.le)
  · ext a
    simp only [Set.mem_inter_iff, aInversions, aUnitRoots, aPairing, Set.mem_ofPred_eq,
      PlacedSkewShape.J, drawingJ, Northwest]
    rw [sk_gamma_eq, sk_gamma_eq]
    constructor
    · rintro ⟨hinv, hu⟩
      refine ⟨hu, ?_⟩
      by_contra hnw
      rw [sk_content_eq, sk_content_eq] at hu
      rw [sk_row_eq, sk_row_eq, sk_col_eq, sk_col_eq] at hnw
      have hle : (S.cell a.val.1).1 ≤ (S.cell a.val.2).1 ∧
          (S.cell a.val.1).2 ≤ (S.cell a.val.2).2 := by
        rcases le_or_gt ((S.cell a.val.1).1 : ℝ) ((S.cell a.val.2).1 : ℝ) with h | h
        · refine ⟨by exact_mod_cast h, ?_⟩
          have : ((S.cell a.val.1).2 : ℝ) ≤ (S.cell a.val.2).2 := by linarith
          exact_mod_cast this
        · have hcol : ¬ ((S.shift : ℝ) + (S.cell a.val.2).2 ≤ (S.shift : ℝ) + (S.cell a.val.1).2) :=
            fun hc => hnw ⟨h, hc⟩
          push Not at hcol
          exfalso
          have hn : (S.cell a.val.2).1 + 1 ≤ (S.cell a.val.1).1 := by
            have : (S.cell a.val.2).1 < (S.cell a.val.1).1 := by exact_mod_cast h
            omega
          have hn' : ((S.cell a.val.2).1 : ℝ) + 1 ≤ (S.cell a.val.1).1 := by exact_mod_cast hn
          linarith
      have := sk_rcs_lt S hp _ a.val.1 a.val.2 rfl hle.1 hle.2 (ne_of_lt a.2)
      exact absurd hinv (not_lt.mpr this.le)
    · rintro ⟨hu, hnw1, hnw2⟩
      refine ⟨?_, hu⟩
      rw [sk_row_eq, sk_row_eq] at hnw1
      rw [sk_col_eq, sk_col_eq] at hnw2
      have h1 : (S.cell a.val.2).1 ≤ (S.cell a.val.1).1 := by exact_mod_cast hnw1.le
      have h2 : (S.cell a.val.2).2 ≤ (S.cell a.val.1).2 := by
        have : ((S.cell a.val.2).2 : ℝ) ≤ (S.cell a.val.1).2 := by linarith
        exact_mod_cast this
      exact sk_rcs_lt S hp _ a.val.2 a.val.1 rfl h1 h2 (ne_of_lt a.2).symm


lemma sk_row_step {p : Equiv.Perm (Fin n)} (hreg : p ∈ aRegion (fun i => (S.gamma i : ℝ)) S.J)
    {i k : Fin n} (hrow : (S.cell k).1 = (S.cell i).1) (hcol : (S.cell k).2 = (S.cell i).2 + 1) :
    p i < p k := by
  have hc : drawingContent S.drawing i < drawingContent S.drawing k := by
    rw [sk_content_eq, sk_content_eq, hrow, hcol]; push_cast; linarith
  have hik := sk_idx_lt_of_content_lt S hc
  let a : ARoot n := ⟨(i, k), hik⟩
  have hu : a ∈ aUnitRoots (fun i => (S.gamma i : ℝ)) := by
    simp only [aUnitRoots, aPairing, Set.mem_ofPred_eq, a]
    rw [sk_gamma_eq, sk_gamma_eq, sk_content_eq, sk_content_eq, hrow, hcol]; push_cast; ring
  have hnJ : a ∉ S.J := by
    simp only [PlacedSkewShape.J, drawingJ, Northwest, Set.mem_ofPred_eq, a, sk_row_eq, hrow]
    intro h; exact lt_irrefl _ h.2.1
  have hni : a ∉ aInversions p := fun hinv => hnJ (hreg.2 ▸ ⟨hinv, hu⟩)
  simp only [aInversions, Set.mem_ofPred_eq, a, not_lt] at hni
  exact lt_of_le_of_ne hni (fun h => ne_of_lt hik (p.injective h))

lemma sk_col_step {p : Equiv.Perm (Fin n)} (hreg : p ∈ aRegion (fun i => (S.gamma i : ℝ)) S.J)
    {i k : Fin n} (hrow : (S.cell k).1 = (S.cell i).1 + 1) (hcol : (S.cell k).2 = (S.cell i).2) :
    p i < p k := by
  have hc : drawingContent S.drawing k < drawingContent S.drawing i := by
    rw [sk_content_eq, sk_content_eq, hrow, hcol]; push_cast; linarith
  have hki := sk_idx_lt_of_content_lt S hc
  let a : ARoot n := ⟨(k, i), hki⟩
  have hu : a ∈ aUnitRoots (fun i => (S.gamma i : ℝ)) := by
    simp only [aUnitRoots, aPairing, Set.mem_ofPred_eq, a]
    rw [sk_gamma_eq, sk_gamma_eq, sk_content_eq, sk_content_eq, hrow, hcol]; push_cast; ring
  have hJ : a ∈ S.J := by
    simp only [PlacedSkewShape.J, drawingJ, Northwest, Set.mem_ofPred_eq, a, sk_row_eq, sk_col_eq]
    rw [sk_content_eq, sk_content_eq, hrow, hcol]
    refine ⟨by push_cast; ring, by push_cast; linarith, le_rfl⟩
  rw [← hreg.2] at hJ
  exact hJ.1

lemma sk_region_rcs {p : Equiv.Perm (Fin n)} (hreg : p ∈ aRegion (fun i => (S.gamma i : ℝ)) S.J) :
    RowColumnStandard S.drawing p := by
  have hrowcase : ∀ (d : ℕ) (i j : Fin n), (S.cell j).2 = (S.cell i).2 + d + 1 →
      (S.cell i).1 = (S.cell j).1 → p i < p j := by
    intro d
    induction d with
    | zero =>
      intro i j h1 h2
      exact sk_row_step S hreg h2.symm (by omega)
    | succ d ih =>
      intro i j h1 h2
      obtain ⟨k, hk⟩ := sk_exists_cell S (a := i) (b := j) (x := (S.cell i).1)
        (y := (S.cell i).2 + 1) le_rfl (by omega) (by omega) (by omega)
      have hik : p i < p k := sk_row_step S hreg (by rw [hk]) (by rw [hk])
      exact hik.trans (ih k j (by rw [hk]; simp; omega) (by rw [hk]; simpa using h2))
  have hcolcase : ∀ (d : ℕ) (i j : Fin n), (S.cell j).1 = (S.cell i).1 + d + 1 →
      (S.cell i).2 = (S.cell j).2 → p i < p j := by
    intro d
    induction d with
    | zero =>
      intro i j h1 h2
      exact sk_col_step S hreg (by omega) h2.symm
    | succ d ih =>
      intro i j h1 h2
      obtain ⟨k, hk⟩ := sk_exists_cell S (a := i) (b := j) (x := (S.cell i).1 + 1)
        (y := (S.cell i).2) (by omega) le_rfl (by omega) (by omega)
      have hik : p i < p k := sk_col_step S hreg (by rw [hk]) (by rw [hk])
      exact hik.trans (ih k j (by rw [hk]; simp; omega) (by rw [hk]; simpa using h2))
  intro i j
  constructor
  · rintro ⟨hr, hc⟩
    rw [sk_row_eq, sk_row_eq] at hr
    rw [sk_col_eq, sk_col_eq] at hc
    have hr' : (S.cell i).1 = (S.cell j).1 := by exact_mod_cast hr
    have hc' : (S.cell i).2 < (S.cell j).2 := by
      have : ((S.cell i).2 : ℝ) < (S.cell j).2 := by linarith
      exact_mod_cast this
    exact hrowcase ((S.cell j).2 - (S.cell i).2 - 1) i j (by omega) hr'
  · rintro ⟨hc, hr⟩
    rw [sk_row_eq, sk_row_eq] at hr
    rw [sk_col_eq, sk_col_eq] at hc
    have hr' : (S.cell i).1 < (S.cell j).1 := by exact_mod_cast hr
    have hc' : (S.cell i).2 = (S.cell j).2 := by
      have : ((S.cell i).2 : ℝ) = (S.cell j).2 := by linarith
      exact_mod_cast this
    exact hcolcase ((S.cell j).1 - (S.cell i).1 - 1) i j (by omega) hc'

end SKAux

theorem solution {n : ℕ} (S : PlacedSkewShape n) :
    ∃ e : SkewTableaux S ≃
      {w : Equiv.Perm (Fin n) //
        w ∈ aRegion (fun i => (S.gamma i : ℝ)) S.J},
      ∀ p : SkewTableaux S, (e p).val = tableauWord p.val :=
  ⟨Equiv.subtypeEquivRight (fun _p => ⟨sk_rcs_region S, sk_region_rcs S⟩), fun _ => rfl⟩

end
