-- Prove2me | Theorems.hex_20.hex_03.Thm_GlobalTheory_HalfGeo_PointClauses_prod_filter_lt
-- name    : GlobalTheory.HalfGeo.PointClauses.prod_filter_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:12.012107+00:00
-- url     : https://prove2.me/theorems/2003f7aa-7cde-5e01-8f2d-b6c62266db18
-- title:
--   Point Clauses: prod filter lt
-- statement:
--   The Point Clauses construction uses the prod filter lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L61-L65

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.PointClauses
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.PointClauses.prod_filter_lt {g k : ℕ} (hk : k ≤ g) (f : Fin g → ℝ) :
    ∏ l ∈ Finset.univ.filter (fun l : Fin g => (l : ℕ) < k), f l = ∏ l : Fin k, f (Fin.castLE hk l) := by sorry
