-- Prove2me | Theorems.hex_42.hex_16.Thm_GlobalTheory_TopRows_nuRow_tauPl_of_isTopPl
-- name    : GlobalTheory.TopRows.nuRow_tauPl_of_isTopPl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:53:55.51036+00:00
-- url     : https://prove2.me/theorems/42167412-8ae2-4b1e-8484-45cfb7fdce7b
-- title:
--   Top Rows: nu Row tau Pl of is Top Pl
-- statement:
--   The Top Rows construction uses the nu Row tau Pl of is Top Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopRowsParams.lean#L10-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopRowsParams.lean#L10-L53

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_87.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopRowsParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.TopRows

theorem GlobalTheory.TopRows.nuRow_tauPl_of_isTopPl {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (j : ℕ) (hj : j < D.R.m)
    (z : Bool × HH D) (hz : IsTopPl D z) :
    DV.nuRow D u (j + 1) (tauPl D z) 0 = (aL L z.2 : ℝ) + (wPl D (j + 1) z - kaJ D (j + 1)) ∧
    DV.nuRow D u (j + 1) (tauPl D z) (D.R.k - 1) = (wPl D (j + 1) z - kaJ D (j + 1)) - (bL L z.2 : ℝ) ∧
    0 ≤ DV.nuRow D u (j + 1) (tauPl D z) (D.R.k - 1) ∧
    DV.nuRow D u (j + 1) (tauPl D z) (D.R.k - 1) ≤ L.sc.b' / L.sc.x + L.etaSz := by sorry
