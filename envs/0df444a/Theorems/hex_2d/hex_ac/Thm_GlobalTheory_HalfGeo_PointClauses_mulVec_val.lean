-- Prove2me | Theorems.hex_2d.hex_ac.Thm_GlobalTheory_HalfGeo_PointClauses_mulVec_val
-- name    : GlobalTheory.HalfGeo.PointClauses.mulVec_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:19.667653+00:00
-- url     : https://prove2.me/theorems/2dac4473-e75a-5262-b893-f482e99dbd64
-- title:
--   Point Clauses: mul Vec val
-- statement:
--   The Point Clauses construction uses the mul Vec val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L54-L59

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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

theorem GlobalTheory.HalfGeo.PointClauses.mulVec_val {C : Type} [CommRing C] {N g m : ℕ} (h : Fin N → Fin g → C) (a : Fin m → Fin g → C) (y : Fin m → C)
    (r : Fin N) : (Matrix.of fun r l => ∑ i, h r i * a l i).mulVec y r = ∑ i, h r i * (∑ l, y l • a l) i := by sorry
