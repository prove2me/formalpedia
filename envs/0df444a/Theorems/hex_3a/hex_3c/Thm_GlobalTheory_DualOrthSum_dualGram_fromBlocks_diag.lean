-- Prove2me | Theorems.hex_3a.hex_3c.Thm_GlobalTheory_DualOrthSum_dualGram_fromBlocks_diag
-- name    : GlobalTheory.DualOrthSum.dualGram_fromBlocks_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:43.448649+00:00
-- url     : https://prove2.me/theorems/3a3c452f-8263-596e-ab52-36b333759375
-- title:
--   Dual Orth Sum: dual Gram from Blocks diag
-- statement:
--   The Dual Orth Sum construction uses the dual Gram from Blocks diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L18-L23

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open Matrix
open GlobalTheory GlobalTheory.DualOrthSum
open GlobalTheory.HermFrame

theorem GlobalTheory.DualOrthSum.dualGram_fromBlocks_diag {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    dualGram (fromBlocks A 0 0 B) = fromBlocks (dualGram A) 0 0 (dualGram B) := by sorry
