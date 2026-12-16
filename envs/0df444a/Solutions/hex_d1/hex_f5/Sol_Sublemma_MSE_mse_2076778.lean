-- Prove2me | solution 1 for Sublemma.MSE.mse_2076778
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:01.421478+00:00
-- url     : https://prove2.me/submissions/dafc9952-5e60-49fc-acbb-540a22e430e5

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_d4.hex_70.Def_Sublemma_Defs_mse_2076778

set_option autoImplicit false

open Sublemma.Defs.mse_2076778
open Problem

private theorem cell_residue (r : Fin 5) : (cell r).1 + 3*(cell r).2 = r.val := by
  fin_cases r <;> decide

theorem solution : ∀ x y : ℤ,
    ∃! z : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x,y) := by
  intro x y
  let residue := (x+3*y)%5
  have hr0 : 0 ≤ residue := Int.emod_nonneg _ (by decide)
  have hr5 : residue < 5 := Int.emod_lt_of_pos _ (by decide)
  let r : Fin 5 := ⟨residue.toNat, by omega⟩
  have hr : (r.val : ℤ) = residue := Int.toNat_of_nonneg hr0
  let dx := x-(cell r).1
  let dy := y-(cell r).2
  have hz : (dx+3*dy)%5 = 0 := by
    have hc := cell_residue r
    dsimp [dx,dy,residue] at hr ⊢
    omega
  let i := (2*dx+dy)/5
  let j := (2*dy-dx)/5
  have hi : 5*i = 2*dx+dy := by dsimp [i]; omega
  have hj : 5*j = 2*dy-dx := by dsimp [j]; omega
  refine ⟨(r,i,j), ?_, ?_⟩
  · apply Prod.ext
    · change (cell r).1 + 2*i-j = x
      dsimp [dx,dy] at hi hj
      omega
    · change (cell r).2 + i+2*j = y
      dsimp [dx,dy] at hi hj
      omega
  · rintro ⟨s,k,l⟩ h
    have hx : (cell s).1 + 2*k-l = x := congrArg Prod.fst h
    have hy : (cell s).2 + k+2*l = y := congrArg Prod.snd h
    have hsr : s = r := by
      apply Fin.ext
      have hc := cell_residue s
      have hs5 := s.isLt
      dsimp [residue] at hr
      omega
    subst s
    dsimp [dx,dy] at hi hj
    have hk : k = i := by omega
    have hl : l = j := by omega
    simp [hk,hl]
