-- Prove2me | Theorems.hex_1f.hex_75.Thm_CirclePackingConstants_sixth_cell_domino_rigidity
-- name    : CirclePackingConstants.sixth_cell_domino_rigidity
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T06:48:12.183929+00:00
-- url     : https://prove2.me/theorems/1f759cff-a8e6-5804-b0ec-761d493dc77d
-- title:
--   Rigidity of four separated points in two adjacent sixth cells
-- statement:
--   Take four integer points of $[0,2560]\times[0,1280]$ with $(|\Delta x|+1)^2+(|\Delta y|+1)^2>1536^2$ for every pair. They can be ordered so that the $i$th horizontal coordinate lies between $847i$ and $847i+19$ for $i=0,1,2,3$. The vertical coordinates alternate between $[0,13]$ and $[1267,1280]$.
--
--   Consequently, a second group of four separated points in $[0,1280]\times[0,2560]$ cannot contain every point of the first group that lies in their common square. In the sixth-cell partition of the 36-point problem, this rules out three doubly occupied cells meeting in a right angle.
-- source:
--   Exact projection inequalities for the 36-circle square packing mesh.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem sixth_cell_domino_rigidity :
    (∀ p : Fin 4 → ℤ × ℤ,
      (∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(p i).1-(p j).1|+1)^2+(|(p i).2-(p j).2|+1)^2) →
      ∃ σ : Equiv.Perm (Fin 4),
        (∀ i, 847*(i.val:ℤ) ≤ (p (σ i)).1 ∧ (p (σ i)).1 ≤ 847*(i.val:ℤ)+19) ∧
        (((p (σ 0)).2≤13 ∧ 1267≤ (p (σ 1)).2 ∧ (p (σ 2)).2≤13 ∧ 1267≤ (p (σ 3)).2) ∨
         (1267≤ (p (σ 0)).2 ∧ (p (σ 1)).2≤13 ∧ 1267≤ (p (σ 2)).2 ∧ (p (σ 3)).2≤13))) ∧
    (∀ p q : Fin 4 → ℤ × ℤ,
      (∀ i, 0≤ (p i).1 ∧ (p i).1≤2560 ∧ 0≤ (p i).2 ∧ (p i).2≤1280) →
      (∀ i, 0≤ (q i).1 ∧ (q i).1≤1280 ∧ 0≤ (q i).2 ∧ (q i).2≤2560) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(p i).1-(p j).1|+1)^2+(|(p i).2-(p j).2|+1)^2) →
      (∀ i j, i≠j → (1536:ℤ)^2 < (|(q i).1-(q j).1|+1)^2+(|(q i).2-(q j).2|+1)^2) →
      (∀ i, (p i).1≤1280 → ∃ j, p i=q j) → False) := by sorry
end CirclePackingConstants
