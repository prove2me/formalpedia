-- Prove2me | Theorems.hex_0c.hex_3f.Thm_HodgeComputer_Formal_CechDeRham_operations_alt_qi
-- name    : HodgeComputer.Formal.CechDeRham.operations_alt_qi
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:12:38.4317+00:00
-- url     : https://prove2.me/theorems/0c3f1764-c667-51ea-8d24-051d82f23308
-- title:
--   HodgeComputer lemma: operations alt qi
-- statement:
--   Formal theorem `HodgeComputer.Formal.CechDeRham.operations_alt_qi` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Operations.lean

import Definitions.hex_0b.hex_7e.Def_HodgeComputerFormal_CechDeRham_OperationsAlt

open CategoryTheory AlgebraicGeometry

universe u

theorem HodgeComputer.Formal.CechDeRham.operations_alt_qi {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated]
    (U : HodgeComputer.CechDeRham.FinAffineCover X) :
    (HodgeComputer.CechDeRham.cechAltIncl sX U).IsQuasiIso := by
  sorry
