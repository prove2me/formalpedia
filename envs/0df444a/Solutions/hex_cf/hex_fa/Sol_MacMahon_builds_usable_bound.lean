-- Prove2me | solution 1 for MacMahon.builds_usable_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:13:56.453461+00:00
-- url     : https://prove2.me/submissions/688e8bbb-c409-4c7e-941d-311c69fed8df

module
public import Definitions.hex_5a.hex_5b.Def_MacMahon_Incidence
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Theorems.hex_9b.hex_56.Thm_MacMahon_cornerAt_mem


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory) (i j : Label) (hij : i ≠ j)
    (hb : Builds a (i,j)) : 8 ≤ usableCount a (i,j) := by
  obtain ⟨f,hf⟩ := hb
  let U := {p : Pair // Usable (i,j) p}
  let g : Slot → ((p : U) × Fin (a p.1)) := fun k =>
    ⟨⟨(f k).1, ⟨cornerAt i j k, cornerAt_mem i j hij k, hf k⟩⟩, (f k).2⟩
  have hg : Function.Injective g := by
    intro k l h
    apply f.injective
    exact congrArg (fun z : ((p : U) × Fin (a p.1)) => (⟨z.1.1,z.2⟩ : Stock a)) h
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_sigma] at hc
  change 8 ≤ ∑ p : U, a p.1 at hc
  have hs : (∑ p : U, a p.1) = usableCount a (i,j) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (Usable (i,j))) (by simp)]
    simp [usableCount, Finset.sum_filter]
  exact hs ▸ hc
end MacMahon
