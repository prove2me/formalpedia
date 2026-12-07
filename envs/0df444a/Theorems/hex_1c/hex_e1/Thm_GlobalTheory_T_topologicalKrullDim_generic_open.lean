-- Prove2me | Theorems.hex_1c.hex_e1.Thm_GlobalTheory_T_topologicalKrullDim_generic_open
-- name    : GlobalTheory.T.topologicalKrullDim_generic_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:48:45.153541+00:00
-- url     : https://prove2.me/theorems/1ce15b63-5958-5079-8092-772dcb8cdeaa
-- title:
--   T: topological Krull Dim generic open
-- statement:
--   The T construction uses the topological Krull Dim generic open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimGenericOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimGenericOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpen
import Mathlib
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpenStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topologicalKrullDim_generic_open : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (M : GlobalTheory.Vert.Model O) (V : M.X.Opens), V ≤ M.gen → (V : Set M.X).Nonempty → topologicalKrullDim (V : Set M.X) = M.relDim := by sorry
