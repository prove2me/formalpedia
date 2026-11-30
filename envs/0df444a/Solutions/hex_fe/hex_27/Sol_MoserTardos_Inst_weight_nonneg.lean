-- Prove2me | solution 1 for MoserTardos.Inst.weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:33.99126+00:00
-- url     : https://prove2.me/submissions/1fa69500-e7a2-43d0-a6fe-259d3f53b9d9

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∀ (d : ℕ) (j : Fin n) (τ : I.Tr d j), 0 ≤ I.weight p d j τ
  | 0, _, τ => PEmpty.elim τ
  | d + 1, j, τ => by
    refine mul_nonneg (hp j) (Finset.prod_nonneg fun k _ => ?_)
    show 0 ≤ (match τ k with
      | none => (1 : ℝ)
      | some σ => I.weight p d k σ)
    cases τ k with
    | none => exact zero_le_one
    | some σ => exact solution hp d k σ
end MoserTardos.Inst
