-- Prove2me | solution 1 for GeneralQPA.lemma_S5_23
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-10T11:25:43.201655+00:00
-- url     : https://prove2.me/submissions/8363ac7b-a6bc-4957-8832-5130e0cb63f4

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-! Generalized Young diagram / gWT helpers for Lemma S5.23. The gYD `Λ` is a `Finset` and
`Fin d` is a `Fintype`, so `Λ → Fin d` is a `Fintype`; the gWTs form a finite set, whose
pointwise maximum and minimum are again gWTs and bound every gWT. -/

/- The finite set of gWTs of `Λ`. -/
noncomputable def gWTFinset (d : ℕ) (Λ : Finset Box) : Finset (Λ → Fin d) :=
  (Finset.univ : Finset (Λ → Fin d)).filter (fun w => IsGWT (d := d) Λ w)

/- The pointwise maximum of the gWTs of `Λ`: `highestGWT d Λ ne b` is the largest value among all
gWTs at the box `b` (well-defined because `ne` makes the set nonempty). -/
noncomputable def highestGWT (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) (b : Λ) : Fin d :=
  (gWTFinset d Λ).image (fun w : Λ → Fin d => w b) |>.max' (Finset.image_nonempty.mpr ne)

/- The pointwise minimum of the gWTs of `Λ`: `lowestGWT d Λ ne b` is the smallest value among all
gWTs at the box `b`. -/
noncomputable def lowestGWT (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) (b : Λ) : Fin d :=
  (gWTFinset d Λ).image (fun w : Λ → Fin d => w b) |>.min' (Finset.image_nonempty.mpr ne)

namespace P2MHole01_8912aa96
open Classical

theorem solution (d : ℕ) (Λ : Finset Box) (h : ∃ (w : ↥Λ → Fin d), IsGWT Λ w) :
  (gWTFinset d Λ).Nonempty := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
end P2MHole01_8912aa96

/- Step 1: if a gWT exists, the finite set of gWTs is nonempty. -/
theorem gWTFinset_nonempty (d : ℕ) (Λ : Finset Box) (h : ∃ w : Λ → Fin d, IsGWT Λ w) :
    (gWTFinset d Λ).Nonempty := by (first | exact P2MHole01_8912aa96.solution d Λ h | (apply P2MHole01_8912aa96.solution <;> assumption))

namespace P2MHole02_3da8099e
attribute [local instance] Classical.propDecidable

/- `w` is a gWT of `Λ` whenever `w` lies in `gWTFinset d Λ` (it is the filter of gWTs). -/
private lemma gwtOfMemGWTFinset (d : ℕ) (Λ : Finset Box) (w : Λ → Fin d) (hw : w ∈ gWTFinset d Λ) :
    IsGWT Λ w := by
  simpa [gWTFinset] using (Finset.mem_filter.mp hw).2

/- The pointwise maximum of the gWTs of `Λ` is again a gWT: at adjacent boxes the max of the
  gWT values is attained by one gWT, which obeys the gWT inequalities itself. -/
theorem solution (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
  IsGWT Λ fun (b : ↥Λ) => highestGWT d Λ ne b := by
  unfold IsGWT
  refine ⟨fun a b h1 h2 => ?_, fun a b h1 h2 => ?_⟩
  · -- horizontal: hw a ≤ hw b
    set S := gWTFinset d Λ with S_def
    have hm : (S.image (fun w => w a)).max' (Finset.image_nonempty.mpr ne) ∈ S.image (fun w => w a) :=
      Finset.max'_mem _ (Finset.image_nonempty.mpr ne)
    rcases (Finset.mem_image.mp hm) with ⟨w, hwS, h⟩
    have hIsG : IsGWT Λ w := gwtOfMemGWTFinset d Λ w hwS
    have h1' : w a ≤ w b := hIsG.1 a b h1 h2
    rw [h] at h1'
    have h2' : w b ≤ (S.image (fun w => w b)).max' (Finset.image_nonempty.mpr ne) :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun w => w b) hwS)
    simpa [highestGWT] using le_trans h1' h2'
  · -- vertical: hw a < hw b
    set S := gWTFinset d Λ with S_def
    have hm : (S.image (fun w => w a)).max' (Finset.image_nonempty.mpr ne) ∈ S.image (fun w => w a) :=
      Finset.max'_mem _ (Finset.image_nonempty.mpr ne)
    rcases (Finset.mem_image.mp hm) with ⟨w, hwS, h⟩
    have hIsG : IsGWT Λ w := gwtOfMemGWTFinset d Λ w hwS
    have h1' : w a < w b := hIsG.2 a b h1 h2
    rw [h] at h1'
    have h2' : w b ≤ (S.image (fun w => w b)).max' (Finset.image_nonempty.mpr ne) :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun w => w b) hwS)
    simpa [highestGWT] using lt_of_lt_of_le h1' h2'
end P2MHole02_3da8099e

-- riskiest
/- Step 2: the pointwise maximum of the gWTs is itself a gWT. -/
theorem highestGWT_isGWT (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
    IsGWT (d := d) Λ (fun b => highestGWT d Λ ne b) := by (first | exact P2MHole02_3da8099e.solution d Λ ne | (apply P2MHole02_3da8099e.solution <;> assumption))

namespace P2MHole03_db506334
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem solution : ∀ (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) (w : ↥Λ → Fin d),
  IsGWT Λ w → ∀ (b : ↥Λ), w b ≤ highestGWT d Λ ne b := by
  intro d Λ ne w hw b
  have hwmem : w ∈ gWTFinset d Λ := by
    dsimp only [gWTFinset]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hw⟩
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun w => w b) hwmem)
end P2MHole03_db506334

/- Step 3: the pointwise maximum is above every gWT, at every box. -/
theorem highestGWT_dominates (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
    ∀ w : Λ → Fin d, IsGWT Λ w → ∀ b, w b ≤ highestGWT d Λ ne b := by (first | (apply P2MHole03_db506334.solution <;> assumption))

namespace P2MHole04_4a8905b8
attribute [local instance] Classical.propDecidable

theorem solution (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
  IsGWT Λ fun (b : ↥Λ) => lowestGWT d Λ ne b := by
  set low := fun (b : ↥Λ) => lowestGWT d Λ ne b
  have hmin : ∀ (w : ↥Λ → Fin d), w ∈ gWTFinset d Λ → ∀ (b : ↥Λ), low b ≤ w b := by
    intro w hw b
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun f : ↥Λ → Fin d => f b) hw)
  have hmem : ∀ (b : ↥Λ), low b ∈ (gWTFinset d Λ).image (fun f : ↥Λ → Fin d => f b) := by
    intro b
    exact Finset.min'_mem _ (Finset.image_nonempty.mpr ne)
  constructor
  · intro a b ha hb
    obtain ⟨wstar, hwstar⟩ := Finset.mem_image.mp (hmem b)
    have hsg : IsGWT Λ wstar := by
      simpa [gWTFinset] using (Finset.mem_filter.mp hwstar.1).2
    calc
      low a ≤ wstar a := hmin wstar hwstar.1 a
      _ ≤ wstar b := hsg.1 a b ha hb
      _ = low b := hwstar.2
  · intro a b ha hb
    obtain ⟨wstar, hwstar⟩ := Finset.mem_image.mp (hmem b)
    have hsg : IsGWT Λ wstar := by
      simpa [gWTFinset] using (Finset.mem_filter.mp hwstar.1).2
    calc
      low a ≤ wstar a := hmin wstar hwstar.1 a
      _ < wstar b := hsg.2 a b ha hb
      _ = low b := hwstar.2
end P2MHole04_4a8905b8

/- Step 4: the pointwise minimum of the gWTs is itself a gWT. -/
theorem lowestGWT_isGWT (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
    IsGWT (d := d) Λ (fun b => lowestGWT d Λ ne b) := by (first | exact P2MHole04_4a8905b8.solution d Λ ne | (apply P2MHole04_4a8905b8.solution <;> assumption))

namespace P2MHole05_b2f9f9fc
set_option maxHeartbeats 1000000

attribute [local instance] Classical.propDecidable

theorem solution : ∀ (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) (w : ↥Λ → Fin d),
  IsGWT Λ w → ∀ (b : ↥Λ), lowestGWT d Λ ne b ≤ w b := by
  intro d Λ ne w hw b
  have hwfin : w ∈ gWTFinset d Λ := by
    rw [gWTFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hw⟩
  have hmem : w b ∈ (gWTFinset d Λ).image (fun w' : ↥Λ → Fin d => w' b) :=
    Finset.mem_image_of_mem (fun w' => w' b) hwfin
  simp only [lowestGWT]
  exact Finset.min'_le _ _ hmem
end P2MHole05_b2f9f9fc

/- Step 5: the pointwise minimum is below every gWT, at every box. -/
theorem lowestGWT_le (d : ℕ) (Λ : Finset Box) (ne : (gWTFinset d Λ).Nonempty) :
    ∀ w : Λ → Fin d, IsGWT Λ w → ∀ b, lowestGWT d Λ ne b ≤ w b := by (first | (apply P2MHole05_b2f9f9fc.solution <;> assumption))

/- Lemma S5.23, PDF 67. If a gYD admits a gWT, it has (not necessarily distinct) lowest and
highest weight gWTs. -/
theorem solution {d : ℕ} (Λ : Finset Box) (h : ∃ w : Λ → Fin d, IsGWT Λ w) :
    (∃ lw : Λ → Fin d, IsLowestGWT Λ lw) ∧ ∃ hw : Λ → Fin d, IsHighestGWT Λ hw := by
  have ne : (gWTFinset d Λ).Nonempty := gWTFinset_nonempty d Λ h
  refine ⟨⟨fun b => lowestGWT d Λ ne b, ?_⟩, ⟨fun b => highestGWT d Λ ne b, ?_⟩⟩
  · exact ⟨lowestGWT_isGWT d Λ ne, lowestGWT_le d Λ ne⟩
  · exact ⟨highestGWT_isGWT d Λ ne, highestGWT_dominates d Λ ne⟩
