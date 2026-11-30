-- Prove2me | Theorems.hex_23.hex_aa.Thm_GlobalTheory_CompanionTheory_CosocleContra_isIrreducible_quot_of_isCoatom
-- name    : GlobalTheory.CompanionTheory.CosocleContra.isIrreducible_quot_of_isCoatom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:02:52.493174+00:00
-- url     : https://prove2.me/theorems/23aa7746-5c46-5e79-b5e3-000bdd1996f2
-- title:
--   Cosocle Contra: is Irreducible quot of is Coatom
-- statement:
--   The Cosocle Contra construction uses the is Irreducible quot of is Coatom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosocleOfContragredientSocle.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosocleOfContragredientSocle.lean#L18-L41

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Definitions.hex_36.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleOfContragredientSocle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosocleContra
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}

theorem GlobalTheory.CompanionTheory.CosocleContra.isIrreducible_quot_of_isCoatom {L : Subrepresentation π} (hL : IsCoatom L) :
    (ProjLine.quot L).IsIrreducible := by sorry
