-- Prove2me | Theorems.hex_1d.hex_43.Thm_SquareMaximality_Dual_InjectiveGraphHom_objective_le_pullback
-- name    : SquareMaximality.Dual.InjectiveGraphHom.objective_le_pullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:23.535928+00:00
-- url     : https://prove2.me/theorems/1d43d447-4e07-5d8a-8668-9e8356339ee8
-- title:
--   Injective Graph Hom: objective le pullback
-- statement:
--   The Injective Graph Hom construction uses the objective le pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L800-L810
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L800-L810

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.InjectiveGraphHom.objective_le_pullback
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : InjectiveGraphHom G H) (a b : V) (f : W → ℝ) :
    dirichletObjective H (e.toEmbedding a) (e.toEmbedding b) f ≤
      dirichletObjective G a b (e.pullback f) := by sorry
