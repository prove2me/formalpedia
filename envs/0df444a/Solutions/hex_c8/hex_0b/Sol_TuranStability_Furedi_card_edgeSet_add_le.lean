-- Prove2me | solution 1 for TuranStability.Furedi.card_edgeSet_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:47:50.660775+00:00
-- url     : https://prove2.me/submissions/8151a284-2a0b-43dd-927d-bf6fe51032f3

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Theorems.hex_8e.hex_66.Thm_TuranStability_Furedi_key_ineq
public import Theorems.hex_43.hex_50.Thm_TuranStability_Furedi_two_mul_ncard_edgeSet

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution {W : Type*} [Finite W] (G : SimpleGraph W) {p : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) :
    ∃ f : W → Fin p, G.edgeSet.ncard + (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard := by
  have _ : 0 < p := hp
  classical
  have := Fintype.ofFinite W
  obtain ⟨f, hf, hle⟩ := key_ineq G p univ (fun t _ => hG t)
  let f' : W → Fin p := fun w => ⟨f w, hf w (mem_univ w)⟩
  refine ⟨f', ?_⟩
  have e1 := two_mul_ncard_edgeSet G
  have e2 := two_mul_ncard_edgeSet (G \ (⊤ : SimpleGraph (Fin p)).comap f')
  have e3 := two_mul_ncard_edgeSet ((⊤ : SimpleGraph (Fin p)).comap f')
  have hl : lhsCount G univ f = (∑ u, ∑ v, if G.Adj u v then 1 else 0) +
      ∑ u, ∑ v, if (G \ (⊤ : SimpleGraph (Fin p)).comap f').Adj u v then 1 else 0 := by
    unfold lhsCount
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj u v <;> by_cases h2 : f u = f v <;> simp [h1, h2, f', Fin.ext_iff]
  have hr : rhsCount univ f =
      ∑ u, ∑ v, if ((⊤ : SimpleGraph (Fin p)).comap f').Adj u v then 1 else 0 := by
    unfold rhsCount
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h2 : f u = f v <;> simp [h2, f', Fin.ext_iff]
  omega
end Furedi
