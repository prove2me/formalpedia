-- Prove2me | Theorems.hex_3c.hex_96.Thm_MoserTardos_Inst_build_injective
-- name    : MoserTardos.Inst.build_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:49:33.330534+00:00
-- url     : https://prove2.me/theorems/3c96e207-07f5-4c98-9f72-237e41fe35d1
-- title:
--   Inst: build injective
-- statement:
--   Different steps resampling `j₀` have different witness trees.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L536-L581
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean#L536-L581

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}

theorem MoserTardos.Inst.build_injective {a₀ : α} {L d : ℕ} {T' : ι × Fin L → α} {s₁ s₂ : ℕ}
    (h₁ : I.logAt (extend a₀ T') s₁ = some j₀) (h₂ : I.logAt (extend a₀ T') s₂ = some j₀)
    (hd₁ : s₁ ≤ d) (hd₂ : s₂ ≤ d)
    (h : I.build (extend a₀ T') s₁ d s₁ j₀ = I.build (extend a₀ T') s₂ d s₂ j₀) : s₁ = s₂ := by sorry
