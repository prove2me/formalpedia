-- Prove2me | Theorems.hex_3b.hex_4c.Thm_GlobalTheory_T_diag_ne_zero_of_triangular_independent
-- name    : GlobalTheory.T.diag_ne_zero_of_triangular_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:35:31.277212+00:00
-- url     : https://prove2.me/theorems/3b4cead0-877a-5294-9797-01f5130d56fa
-- title:
--   T: diag ne zero of triangular independent
-- statement:
--   The T construction uses the diag ne zero of triangular independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagNeZeroOfTriangularIndependentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagNeZeroOfTriangularIndependentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagNeZeroOfTriangularIndependent
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagNeZeroOfTriangularIndependentStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diag_ne_zero_of_triangular_independent : ∀ (T : Type) (m : T → ℕ) (K : Type) [Field K] (ι : Type) (c c' : Let m → ι → K) (d : Let m → K), (∀ τ, LinearIndependent K fun j : Fin (m τ) => c' ⟨τ, j⟩) → Tri c c' d → ∀ z, d z ≠ 0 := by sorry
