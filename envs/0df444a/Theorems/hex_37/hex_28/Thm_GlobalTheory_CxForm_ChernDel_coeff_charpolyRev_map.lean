-- Prove2me | Theorems.hex_37.hex_28.Thm_GlobalTheory_CxForm_ChernDel_coeff_charpolyRev_map
-- name    : GlobalTheory.CxForm.ChernDel.coeff_charpolyRev_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:31:48.825588+00:00
-- url     : https://prove2.me/theorems/37289f42-d587-578f-ae15-3d770f8a4774
-- title:
--   Chern Del: coeff charpoly Rev map
-- statement:
--   The Chern Del construction uses the coeff charpoly Rev map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelChernFormOfGramMatrixEqZero.lean#L138-L145

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_2f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormOfGramMatrixAtHolomorphicFrameChange
import Definitions.hex_30.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelChernFormOfGramMatrixEqZero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDel
variable {n : ℕ}

theorem GlobalTheory.CxForm.ChernDel.coeff_charpolyRev_map {R S r : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] (f : R →+* S)
    (M : Matrix r r R) (j : ℕ) : (M.map f).charpolyRev.coeff j = f (M.charpolyRev.coeff j) := by sorry
