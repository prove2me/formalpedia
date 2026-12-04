-- Prove2me | Theorems.hex_46.hex_51.Thm_GlobalTheory_Pst_StLat_acris0_le_sa
-- name    : GlobalTheory.Pst.StLat.acris0_le_sa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:32:30.598482+00:00
-- url     : https://prove2.me/theorems/4651c8cf-ddd8-59db-ad21-065e8b22bf80
-- title:
--   St Lat: acris0 le sa
-- statement:
--   The St Lat construction uses the acris0 le sa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DivPowerEnvelopeMemAinfAdjoinBeta.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DivPowerEnvelopeMemAinfAdjoinBeta.lean#L11-L35

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_NonemptyAlgebra
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivPowerEnvelopeMemAinfAdjoinBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat

theorem GlobalTheory.Pst.StLat.acris0_le_sa : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), ϖ.untilt = ((l : ℕ) : Per.OC l) →
    ∀ a : Per.Acris0 l, (a : Per.AinfP l) ∈ Sa ϖ := by sorry
