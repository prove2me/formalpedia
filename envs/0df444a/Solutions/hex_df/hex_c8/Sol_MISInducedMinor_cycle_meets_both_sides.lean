-- Prove2me | solution 1 for MISInducedMinor.cycle_meets_both_sides
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:10:08.395325+00:00
-- url     : https://prove2.me/submissions/4f01f623-9b41-4982-be42-a94e0c97e9c7

import Mathlib
import Definitions.hex_e9.hex_4b.Def_MISInducedMinor_bonnetG

set_option autoImplicit false

namespace MISCMBS
open MISInducedMinor

theorem main (R C : ℕ) (v : Fin R × Fin C × Fin 2)
    (c : (bonnetG R C).Walk v v) (hc : c.IsCycle) :
    ∃ (i i' : Fin R) (j : Fin C), (i, j, 0) ∈ c.support ∧ (i', j, 1) ∈ c.support := by
  by_contra H
  push Not at H
  -- sides within a column are constant on the support
  have hside : ∀ x ∈ c.support, ∀ y ∈ c.support, x.2.1 = y.2.1 → x.2.2 = y.2.2 := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, j, s⟩ := x
    obtain ⟨i', j', s'⟩ := y
    simp only at hxy hne
    subst hxy
    fin_cases s <;> fin_cases s'
    · exact hne rfl
    · exact H i i' j hx hy
    · exact H i' i j hy hx
    · exact hne rfl
  have hrow : ∀ x ∈ c.support, ∀ y ∈ c.support, (bonnetG R C).Adj x y →
      x.1 = y.1 ∧ (x.2.1.val + 1 = y.2.1.val ∨ y.2.1.val + 1 = x.2.1.val) := by
    intro x hx y hy hadj
    rcases hadj with ⟨h1, h2⟩ | h
    · exact absurd (hside x hx y hy h1) h2
    · exact h
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image (fun x => x.2.1.val)
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hw
  set c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hnil : ¬ c'.Nil := hc'.not_nil
  have ha : c'.snd ∈ c.support := by
    rw [← c.mem_support_rotate_iff w hw]; exact c'.getVert_mem_support 1
  have hb : c'.penultimate ∈ c.support := by
    rw [← c.mem_support_rotate_iff w hw]; exact c'.getVert_mem_support _
  have hwa := hrow w hw _ ha (c'.adj_snd hnil)
  have hbw := hrow _ hb w hw (c'.adj_penultimate hnil)
  have hma := hmax _ (List.mem_toFinset.2 ha)
  have hmb := hmax _ (List.mem_toFinset.2 hb)
  apply hc'.snd_ne_penultimate
  have hcol : c'.snd.2.1 = c'.penultimate.2.1 := by
    apply Fin.ext; omega
  have hs := hside _ ha _ hb hcol
  exact Prod.ext (hwa.1.symm.trans hbw.1.symm) (Prod.ext hcol hs)

end MISCMBS

open MISInducedMinor in
theorem solution (R C : ℕ) (v : Fin R × Fin C × Fin 2)
    (c : (bonnetG R C).Walk v v) (hc : c.IsCycle) :
    ∃ (i i' : Fin R) (j : Fin C), (i, j, 0) ∈ c.support ∧ (i', j, 1) ∈ c.support :=
  MISCMBS.main R C v c hc

#print axioms solution
