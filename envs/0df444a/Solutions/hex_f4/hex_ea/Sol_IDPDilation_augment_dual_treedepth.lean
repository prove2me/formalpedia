-- Prove2me | solution 1 for IDPDilation.augment_dual_treedepth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:22.915415+00:00
-- url     : https://prove2.me/submissions/dea5b4b2-8038-42a5-a5ac-e6350b6739d1

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation.TDAux.AU
open FourBlockIP.FPT

theorem mono {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) : DualTDLe A (d + 1) S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 => exact DualTDLe.split _ S T hd hS hT hsep ih1 ih2
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

theorem augment_same {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {S : Finset (Fin m)}
    (h : DualTDLe A d S) : DualTDLe (augment A) d S := by
  induction h with
  | empty d => exact DualTDLe.empty _
  | split d S T hd hS hT hsep _ _ ih1 ih2 =>
    refine DualTDLe.split _ S T hd hS hT ?_ ih1 ih2
    intro i hi i' hi' j
    unfold augment
    by_cases hj : j.val < n
    · simp only [hj, dite_true]; exact hsep i hi i' hi' _
    · simp only [hj, dite_false]
      by_cases h1 : j.val - n = i.val
      · right
        have hne : i ≠ i' := fun e => Finset.disjoint_left.1 hd hi (e ▸ hi')
        have : j.val - n ≠ i'.val := fun e => hne (Fin.ext (h1 ▸ e))
        simp [this]
      · left; simp [h1]
  | remove d S i hi _ ih => exact DualTDLe.remove _ S i hi ih

theorem augment_dual_td {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ)
    (h : DualTDLe A d Finset.univ) : DualTDLe (augment A) (d + 1) Finset.univ :=
  mono _ (augment_same A h)

end IDPDilation.TDAux.AU

open FourBlockIP.FPT IDPDilation in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) (S : Finset (Fin m))
    (h : DualTDLe A d S) : DualTDLe (augment A) d S ∧ DualTDLe (augment A) (d + 1) S :=
  ⟨IDPDilation.TDAux.AU.augment_same A h, IDPDilation.TDAux.AU.mono _ (IDPDilation.TDAux.AU.augment_same A h)⟩
