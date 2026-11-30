-- Prove2me | Theorems.hex_1d.hex_23.Thm_GlobalTheory_HomFixCond_gs_finsum
-- name    : GlobalTheory.HomFixCond.gs_finsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:33.508223+00:00
-- url     : https://prove2.me/theorems/1d231aa5-aa0c-5569-9471-b720c8c1d929
-- title:
--   Hom Fix Cond: gs finsum
-- statement:
--   The Hom Fix Cond construction uses the gs finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTestHomMatrixOfProportionalGeneratingCombinati.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTestHomMatrixOfProportionalGeneratingCombinati.lean#L71-L73

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGeneratorIsoBundleOfMatrixRelationStatement
import Definitions.hex_12.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoNormalisationAtZeroSectionStatement
import Definitions.hex_39.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestHomMatrixOfProportionalGeneratingCombinati
import Theorems.hex_b1.hex_af.Thm_GlobalTheory_HomFixNorm_gs_finsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixCond

theorem GlobalTheory.HomFixCond.gs_finsum {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (h : f y ∈ U) {n : ℕ} (a : Fin n → Γ(X, U)) :
    gs f y U (∑ i, a i) = ∑ i, gs f y U (a i) := by sorry
