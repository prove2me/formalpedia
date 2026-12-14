-- Prove2me | Theorems.hex_32.hex_3c.Thm_TransducerLCU_substituteTwoQuerySandwich
-- name    : TransducerLCU.substituteTwoQuerySandwich
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T14:25:27.336757+00:00
-- url     : https://prove2.me/theorems/323cf904-baca-54e7-aeaa-c08414dea33a
-- title:
--   Substitution and compression for a two-query oracle sandwich
-- statement:
--   Let a hidden unitary be realized by fixed gates around one forward and one adjoint controlled call to a common oracle. A circuit in that hidden unitary, including adjoint and controlled calls, compiles into the original oracle with at most twice as many calls. When the old public system contains its own distinguished ancilla, the compiled circuit may postselect those ancilla coordinates in addition to the outer ones. Its unit-normalized, exact signal block is the corresponding compression of the original circuit's signal block.
-- source:
--   Auxiliary statement for arXiv:2609.40073v1, Sections 3 and 4.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.substituteTwoQuerySandwich
    (Sys O : Type) [Fintype Sys] [DecidableEq Sys] [Fintype O] [DecidableEq O]
    (k t m : ℕ) :
    let X := Fin (k + 1) × Sys
    let H := X ⊕ Fin t
    ∀ (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
      (G₀ G₁ G₂ : Matrix H H ℂ),
      G₀ ∈ Matrix.unitaryGroup _ ℂ → G₁ ∈ Matrix.unitaryGroup _ ℂ →
      G₂ ∈ Matrix.unitaryGroup _ ℂ →
      ∀ (circ : OracleCircuit Unit (fun _ => H) X),
        ∃ out : OracleCircuit Unit (fun _ => O) Sys,
          out.queryCount ≤ 2 * circ.queryCount ∧
          ∀ (Q : Matrix O O ℂ) (V : Matrix X X ℂ),
            Q ∈ Matrix.unitaryGroup O ℂ →
            let T := G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀
            circ.IsBlockEncodingAt (fun _ => T) 1 0 V →
            out.IsBlockEncodingAt (fun _ => Q) 1 0 (blockOf V 0) := by sorry
