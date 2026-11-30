-- Prove2me | Theorems.hex_12.hex_b3.Thm_GlobalTheory_Mem_Top_twCoverPair_of_tie
-- name    : GlobalTheory.Mem.Top.twCoverPair_of_tie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:41.444129+00:00
-- url     : https://prove2.me/theorems/12b3b225-022e-58e9-ba59-1aed3018bd7b
-- title:
--   Top: tw Cover Pair of tie
-- statement:
--   The Top construction uses the tw Cover Pair of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosIffSideMemMax.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PosIffSideMemMax.lean#L60-L68

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Definitions.hex_65.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosIffSideMemMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.twCoverPair_of_tie (D : D7) (c : NChoice D) (h : NChTie D c) : TwCoverPair D := by sorry
