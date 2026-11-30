-- Prove2me | Theorems.hex_28.hex_c1.Thm_BN_mem_pi_Icc_iff
-- name    : BN.mem_pi_Icc_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:41:42.500141+00:00
-- url     : https://prove2.me/theorems/28c17902-6283-5229-b0a9-54fe1684dd81
-- title:
--   BN: mem pi Icc iff
-- statement:
--   The BN construction uses the mem pi Icc iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L194-L196
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L194-L196

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.mem_pi_Icc_iff {u : V → ℝ} :
    u ∈ univ.pi (fun _ : V => Icc (-1 : ℝ) 1) ↔ ∀ i, u i ∈ Icc (-1 : ℝ) 1 := by sorry
