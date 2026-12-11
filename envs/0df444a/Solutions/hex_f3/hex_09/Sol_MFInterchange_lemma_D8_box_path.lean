-- Prove2me | solution 1 for MFInterchange.lemma_D8_box_path
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:13:30.473043+00:00
-- url     : https://prove2.me/submissions/527b2bfe-12e2-405f-9742-6507c697bf91

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

/-! The exchange step is adapted from the accepted proof of `MFInterchange.lemma_D_4`. -/

namespace D8BoxAux
open MFInterchange

private theorem shape_sdiff_nonempty {d n : ℕ} {lam mu : Omega d n} (h : lam ≠ mu) :
    (lam.val.cells \ mu.val.cells).Nonempty := by
  classical
  apply Finset.sdiff_nonempty.mpr
  intro hsub
  apply h
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le hsub
  change mu.val.card ≤ lam.val.card
  rw [mu.property.1,lam.property.1]

private theorem weight_strict {a b : ℕ × ℕ} (h : a ≤ b) (hne : a ≠ b) :
    a.1+a.2 < b.1+b.2 := by
  have h₁ := h.1
  have h₂ := h.2
  by_contra! h'
  exact hne (Prod.ext (by omega) (by omega))

private theorem height_of_cell_subset {d n : ℕ} (s : YoungDiagram) (lam mu : Omega d n)
    (h : ∀ c ∈ s, c ∈ lam.val ∨ c ∈ mu.val) : s.colLen 0 ≤ d := by
  by_contra! hh
  rcases h (d,0) (YoungDiagram.mem_iff_lt_colLen.mpr hh) with hl | hm
  · exact (Nat.not_lt_of_ge lam.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hl)
  · exact (Nat.not_lt_of_ge mu.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hm)

/-- Exchange a maximal excess cell for a minimal missing cell. Both
intermediate shapes remain lower sets in the product order. -/
private theorem young_step_toward {d n : ℕ} (lam mu : Omega d n) (hne : lam ≠ mu) :
    ∃ rho : Omega d n, (rho.val.cells ⊆ lam.val.cells ∪ mu.val.cells ∧
       lam.val.cells ∩ mu.val.cells ⊆ rho.val.cells) ∧ Adj lam rho ∧
       (rho.val.cells \ mu.val.cells).card < (lam.val.cells \ mu.val.cells).card := by
  classical
  let weight (p : ℕ × ℕ) := p.1+p.2
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image _ weight (shape_sdiff_nonempty hne)
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ weight (shape_sdiff_nonempty hne.symm)
  obtain ⟨haL,haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbM,hbL⟩ := Finset.mem_sdiff.mp hb
  let mid : YoungDiagram := {
    cells := lam.val.cells.erase a
    isLowerSet := by
      intro y x hxy hy
      obtain ⟨hyne,hyL⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_erase.mpr
      refine ⟨?_,lam.val.isLowerSet hxy hyL⟩
      rintro rfl
      have hyM : y ∉ mu.val.cells := fun hy => haM (mu.val.isLowerSet hxy hy)
      exact (not_lt_of_ge (hmax y (Finset.mem_sdiff.mpr ⟨hyL,hyM⟩))) (weight_strict hxy hyne.symm) }
  have hmid (x) : x ∈ mid ↔ x ≠ a ∧ x ∈ lam.val := Finset.mem_erase
  let top : YoungDiagram := {
    cells := insert b mid.cells
    isLowerSet := by
      intro y x hxy hy
      rcases Finset.mem_insert.mp hy with hyb | hy
      · subst y
        by_cases hx : x = b
        · exact Finset.mem_insert.mpr (Or.inl hx)
        · have hxM := mu.val.isLowerSet hxy hbM
          have hxL : x ∈ lam.val.cells := by
            by_contra hxL
            exact (not_lt_of_ge (hmin x (Finset.mem_sdiff.mpr ⟨hxM,hxL⟩))) (weight_strict hxy hx)
          have hxa : x ≠ a := fun he => haM (he ▸ hxM)
          exact Finset.mem_insert.mpr (Or.inr ((hmid _).mpr ⟨hxa,hxL⟩))
      · exact Finset.mem_insert.mpr (Or.inr (mid.isLowerSet hxy hy)) }
  have htop (x) : x ∈ top ↔ x = b ∨ x ∈ mid := Finset.mem_insert
  have mid_card : mid.card = n-1 := (Finset.card_erase_of_mem haL).trans (congrArg (·-1) lam.property.1)
  have mid_height := height_of_cell_subset mid lam mu (fun x hx => Or.inl ((hmid x).mp hx).2)
  have hbmid : b ∉ mid.cells := fun hx => hbL ((hmid _).mp hx).2
  have top_card : top.card = n := by
    change (insert b mid.cells).card = n
    rw [Finset.card_insert_of_notMem hbmid]
    change mid.card + 1 = n
    have hp := Finset.card_pos.mpr ⟨a,haL⟩
    change 0 < lam.val.card at hp
    rw [lam.property.1] at hp
    omega
  have top_height := height_of_cell_subset top lam mu (by
    intro x hx
    rcases (htop _).mp hx with rfl | h
    · exact Or.inr hbM
    · exact Or.inl ((hmid _).mp h).2)
  let rho : Omega d n := ⟨top,top_card,top_height⟩
  have hsets : rho.val.cells \ mu.val.cells = (lam.val.cells \ mu.val.cells).erase a := by
    ext x
    change x ∈ insert b (lam.val.cells.erase a) \ mu.val.cells ↔ _
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
    grind
  have hcount : (rho.val.cells \ mu.val.cells).card < (lam.val.cells \ mu.val.cells).card := by
    rw [hsets]
    exact Finset.card_erase_lt_of_mem ha
  have hbox : rho.val.cells ⊆ lam.val.cells ∪ mu.val.cells ∧
      lam.val.cells ∩ mu.val.cells ⊆ rho.val.cells := by
    constructor
    · intro x hx
      change x ∈ insert b (lam.val.cells.erase a) at hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hx⟩
      · exact Finset.mem_union_right _ hbM
      · exact Finset.mem_union_left _ hx
    · intro x hx
      obtain ⟨hxl, hxm⟩ := Finset.mem_inter.mp hx
      change x ∈ insert b (lam.val.cells.erase a)
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hxl⟩)
      rintro rfl
      exact haM hxm
  refine ⟨rho,hbox,⟨⟨mid,mid_card,mid_height⟩,?_,?_⟩,hcount⟩
  · exact fun _ hx => ((hmid _).mp hx).2
  · exact fun _ hx => (htop _).mpr (Or.inr hx)

/-- Exchange paths stay inside the box `λ ∩ μ ⊆ η ⊆ λ ∪ μ`. -/
private theorem young_path_box {d n : ℕ} (lam mu : Omega d n) :
    ∃ (l : ℕ) (eta : ℕ → Omega d n), eta 0 = lam ∧ eta l = mu ∧
      (∀ j < l, Adj (eta j) (eta (j+1))) ∧
      ∀ j ≤ l, (eta j).val.cells ⊆ lam.val.cells ∪ mu.val.cells ∧
        lam.val.cells ∩ mu.val.cells ⊆ (eta j).val.cells := by
  classical
  by_cases h : lam = mu
  · subst h
    refine ⟨0, fun _ => lam, rfl, rfl, by simp, fun _ _ => ⟨Finset.subset_union_left,
      Finset.inter_subset_left⟩⟩
  · obtain ⟨rho,⟨hb1,hb2⟩,ha,hdec⟩ := young_step_toward lam mu h
    obtain ⟨l,eta,he0,hel,he,hbox⟩ := young_path_box rho mu
    refine ⟨l+1,(fun j => Nat.casesOn j lam eta),rfl,hel,?_,?_⟩
    · rintro (_ | j) hj
      · simpa [he0] using ha
      · exact he j (by omega)
    · rintro (_ | j) hj
      · exact ⟨Finset.subset_union_left, Finset.inter_subset_left⟩
      · obtain ⟨h1, h2⟩ := hbox j (by omega)
        refine ⟨fun x hx => ?_, fun x hx => h2 ?_⟩
        · rcases Finset.mem_union.mp (h1 hx) with hx | hx
          · exact hb1 hx
          · exact Finset.mem_union_right _ hx
        · exact Finset.mem_inter.mpr ⟨hb2 hx, (Finset.mem_inter.mp hx).2⟩
termination_by (lam.val.cells \ mu.val.cells).card
decreasing_by exact hdec

private theorem rows_box {d n : ℕ} (lam mu eta : Omega d n)
    (h1 : eta.val.cells ⊆ lam.val.cells ∪ mu.val.cells)
    (h2 : lam.val.cells ∩ mu.val.cells ⊆ eta.val.cells) (i : Fin d) :
    min (rows lam i) (rows mu i) ≤ rows eta i ∧ rows eta i ≤ max (rows lam i) (rows mu i) := by
  simp only [rows]
  constructor
  · by_contra hc
    push Not at hc
    have hl : (i.val, eta.val.rowLen i) ∈ lam.val.cells :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hc (min_le_left _ _))
    have hm : (i.val, eta.val.rowLen i) ∈ mu.val.cells :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hc (min_le_right _ _))
    have := h2 (Finset.mem_inter.mpr ⟨hl, hm⟩)
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp this)
  · rcases Nat.eq_zero_or_pos (eta.val.rowLen i) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hc : (i.val, eta.val.rowLen i - 1) ∈ eta.val.cells :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      rcases Finset.mem_union.mp (h1 hc) with hx | hx
      · have := YoungDiagram.mem_iff_lt_rowLen.mp hx
        exact le_trans (by omega) (le_max_left _ _)
      · have := YoungDiagram.mem_iff_lt_rowLen.mp hx
        exact le_trans (by omega) (le_max_right _ _)

end D8BoxAux

open MFInterchange D8BoxAux

theorem solution {d n : ℕ} (lam μ : Omega d n) :
    ∃ (ℓ : ℕ) (η : ℕ → Omega d n), η 0 = lam ∧ η ℓ = μ ∧ IsLegalPath η ℓ ∧
      ∀ j ≤ ℓ, ∀ i : Fin d, min (rows lam i) (rows μ i) ≤ rows (η j) i ∧
        rows (η j) i ≤ max (rows lam i) (rows μ i) := by
  obtain ⟨l, eta, h0, hl, hadj, hbox⟩ := young_path_box lam μ
  exact ⟨l, eta, h0, hl, hadj, fun j hj i => rows_box lam μ (eta j) (hbox j hj).1 (hbox j hj).2 i⟩
