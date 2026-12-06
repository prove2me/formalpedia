-- Prove2me | Theorems.hex_3c.hex_96.Thm_P2M_GlobalTheory_QuotStage_quotGram_eq_inv_toBlocks___97b714cd9b90
-- name    : P2M_GlobalTheory_QuotStage_quotGram_eq_inv_toBlocks___97b714cd9b90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:21.223984+00:00
-- url     : https://prove2.me/theorems/3c962cef-a702-5c7e-bfd9-7e497a59e836
-- title:
--   P2 M Global Theory Quot Stage quot Gram eq inv to Blocks   97b714cd9b90: P2 M Global Theory Quot Stage quot Gram eq inv to Blocks   97b714cd9b90
-- statement:
--   The P2 M Global Theory Quot Stage quot Gram eq inv to Blocks   97b714cd9b90 construction uses the P2 M Global Theory Quot Stage quot Gram eq inv to Blocks   97b714cd9b90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotStages.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotStages.lean#L13-L27

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotStages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.QuotStage
open Matrix

theorem P2M_GlobalTheory_QuotStage_quotGram_eq_inv_toBlocks___97b714cd9b90 {m l : Type} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (hH : IsUnit H.det)
    (hu : IsUnit (subGram H).det) : quotGram H = (H⁻¹.toBlocks₂₂)⁻¹ := by sorry

alias «GlobalTheory».«QuotStage».«quotGram_eq_inv_toBlocks₂₂» := P2M_GlobalTheory_QuotStage_quotGram_eq_inv_toBlocks___97b714cd9b90
