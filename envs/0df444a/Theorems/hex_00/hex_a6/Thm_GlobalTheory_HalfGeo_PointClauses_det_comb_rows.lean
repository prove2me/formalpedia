-- Prove2me | Theorems.hex_00.hex_a6.Thm_GlobalTheory_HalfGeo_PointClauses_det_comb_rows
-- name    : GlobalTheory.HalfGeo.PointClauses.det_comb_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:10:18.500487+00:00
-- url     : https://prove2.me/theorems/00a61d5e-10ca-5dc3-ba39-f17fb290d4d2
-- title:
--   Point Clauses: det comb rows
-- statement:
--   The Point Clauses construction uses the det comb rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointResultOfFull.lean#L30-L41

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.HalfGeo.PointClauses.det_comb_rows {C : Type} [CommRing C] {N k : ℕ} (n : Fin k → Fin N → C) (V : Fin N → Fin k → C) :
    (Matrix.of fun r l : Fin k => ∑ m, n r m * V m l).det =
      ∑ s : Fin k → Fin N, (∏ r, n r (s r)) * (Matrix.of fun r l : Fin k => V (s r) l).det := by sorry
