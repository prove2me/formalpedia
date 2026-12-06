-- Prove2me | solution 1 for ParityCubes.complement_input
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:12:56.566406+00:00
-- url     : https://prove2.me/submissions/9af668f8-4e63-4601-b126-53408710fa31

import Mathlib
import Definitions.hex_85.hex_99.Def_ParityCubes_cubeSum

set_option autoImplicit false

namespace ParityCubes

namespace ComplementProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Flip the `i`-th input. -/
def flp (i : α) (x : α → Bool) : α → Bool := Function.update x i (!x i)

omit [Fintype α] in
theorem flp_flp (i : α) (x : α → Bool) : flp i (flp i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flp]
  · simp [flp, Function.update_of_ne h]

omit [Fintype α] in
theorem agree_flp (i : α) (S : Finset α) (x y : α → Bool)
    (h : ∀ j, j ∉ S → x j = y j) : ∀ j, j ∉ S → flp i x j = flp i y j := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp [flp, h j hj]
  · simp [flp, Function.update_of_ne hji, h j hj]

theorem cubeSum_flp (f : (α → Bool) → Bool) (i : α) (S : Finset α) (y : α → Bool) :
    cubeSum (fun x => f (flp i x)) S y = cubeSum f S (flp i y) := by
  unfold cubeSum
  congr 2
  apply Finset.card_bij' (fun x _ => flp i x) (fun x _ => flp i x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨agree_flp i S x y hx.1, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, by rw [flp_flp]; exact hx.2⟩
    have := agree_flp i S x (flp i y) hx.1
    rwa [flp_flp] at this
  · intro x _; exact flp_flp i x
  · intro x _; exact flp_flp i x

theorem complement_input (f : (α → Bool) → Bool) (i : α) :
    let flip : (α → Bool) → (α → Bool) := fun x => Function.update x i (!x i)
    let g : (α → Bool) → Bool := fun x => f (flip x)
    (∀ (S : Finset α) (y : α → Bool), cubeSum g S y = cubeSum f S (flip y)) ∧
    (∀ S : Finset α, IsCertificate g S ↔ IsCertificate f S) ∧
    (∀ S : Finset α, IsZeroCube g S ↔ IsZeroCube f S) ∧
    cert g = cert f ∧ zeta g = zeta f := by
  intro flip g
  have hc : ∀ (S : Finset α) (y : α → Bool), cubeSum g S y = cubeSum f S (flip y) :=
    fun S y => cubeSum_flp f i S y
  have hall : ∀ (S : Finset α) (b : Bool),
      (∀ y, cubeSum g S y = b) ↔ (∀ y, cubeSum f S y = b) := by
    intro S b
    constructor
    · intro h y
      have := h (flip y)
      rwa [hc, show flip (flip y) = y from flp_flp i y] at this
    · intro h y
      rw [hc]
      exact h _
  have hcert : ∀ S : Finset α, IsCertificate g S ↔ IsCertificate f S := fun S =>
    and_congr_right fun _ => hall S true
  have hzero : ∀ S : Finset α, IsZeroCube g S ↔ IsZeroCube f S := fun S =>
    and_congr_right fun _ => hall S false
  refine ⟨hc, hcert, hzero, ?_, ?_⟩
  · unfold cert
    congr 1
    funext S
    rw [show IsCertificate g S = IsCertificate f S from propext (hcert S)]
  · unfold zeta
    congr 1
    funext S
    rw [show IsZeroCube g S = IsZeroCube f S from propext (hzero S)]

end ComplementProof

end ParityCubes

open ParityCubes in
theorem solution {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool) (i : α) :
    let flip : (α → Bool) → (α → Bool) := fun x => Function.update x i (!x i)
    let g : (α → Bool) → Bool := fun x => f (flip x)
    (∀ (S : Finset α) (y : α → Bool), cubeSum g S y = cubeSum f S (flip y)) ∧
    (∀ S : Finset α, IsCertificate g S ↔ IsCertificate f S) ∧
    (∀ S : Finset α, IsZeroCube g S ↔ IsZeroCube f S) ∧
    cert g = cert f ∧ zeta g = zeta f :=
  ComplementProof.complement_input f i

