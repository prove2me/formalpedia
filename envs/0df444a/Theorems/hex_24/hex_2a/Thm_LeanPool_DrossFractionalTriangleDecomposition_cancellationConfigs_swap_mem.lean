-- Prove2me | Theorems.hex_24.hex_2a.Thm_LeanPool_DrossFractionalTriangleDecomposition_cancellationConfigs_swap_mem
-- name    : LeanPool.DrossFractionalTriangleDecomposition.cancellationConfigs_swap_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:25:15.989924+00:00
-- url     : https://prove2.me/theorems/242a0818-df80-53e5-8885-456c9db28ffc
-- title:
--   Dross Fractional Triangle Decomposition: cancellation Configs swap mem
-- statement:
--   Interchanging the transfer edges gives another valid configuration.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CancellationConfigs.lean#L34-L185
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CancellationConfigs.lean#L34-L185

module
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
public import Definitions.hex_b3.hex_bd.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.cancellationConfigs_swap_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (p : Finset V × Sym2 V × Sym2 V)
    (hp : p ∈ cancellationConfigs G e) :
    ((e.toFinset ∪ p.2.2.toFinset, p.2.2, p.2.1) :
      Finset V × Sym2 V × Sym2 V) ∈ cancellationConfigs G e := by sorry
