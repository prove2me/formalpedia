-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.affine_point_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:05:18.586559+00:00
-- url     : https://prove2.me/submissions/eebde67b-87bb-4107-bcfc-13f9b72b6d7e

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
namespace QuantumOnePCA369.PauliPCA.APaux
open QuantumOnePCA369.PauliPCA
theorem affine_sum {m : ℕ} {V : Type*} [AddCommMonoid V] (x : Bits m) (f : Bits m → V) :
    ∑ q : SymF2 m × Bits m, f (q.1.1.mulVec x + q.2) = Fintype.card (SymF2 m) • ∑ u, f u := by
  rw [Fintype.sum_prod_type]
  have h : ∀ A : SymF2 m, ∑ c : Bits m, f (A.1.mulVec x + c) = ∑ u, f u := fun A =>
    Fintype.sum_equiv (Equiv.addLeft (A.1.mulVec x)) _ _ (fun c => rfl)
  rw [Finset.sum_congr rfl fun A _ => h A, Finset.sum_const, Finset.card_univ]
theorem affine_point_uniform {m : ℕ} (x u : Bits m) :
    (Finset.univ.filter (fun q : SymF2 m × Bits m => q.1.1.mulVec x + q.2 = u)).card =
      Fintype.card (SymF2 m) := by
  rw [Finset.card_filter]
  rw [affine_sum x (fun v => if v = u then 1 else 0)]
  simp
end QuantumOnePCA369.PauliPCA.APaux
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {m d : ℕ} (x u : Bits m), (Finset.univ.filter (fun q : SymF2 m × Bits m => q.1.1.mulVec x + q.2 = u)).card = Fintype.card (SymF2 m) ∧ ∀ f : Bits m → Matrix (Fin d) (Fin d) ℂ, ∑ q : SymF2 m × Bits m, f (q.1.1.mulVec x + q.2) = Fintype.card (SymF2 m) • ∑ v, f v := by
  intro m d x u
  exact ⟨QuantumOnePCA369.PauliPCA.APaux.affine_point_uniform x u, fun f => QuantumOnePCA369.PauliPCA.APaux.affine_sum x f⟩
