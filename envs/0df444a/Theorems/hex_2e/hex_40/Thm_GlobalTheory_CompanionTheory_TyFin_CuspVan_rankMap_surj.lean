-- Prove2me | Theorems.hex_2e.hex_40.Thm_GlobalTheory_CompanionTheory_TyFin_CuspVan_rankMap_surj
-- name    : GlobalTheory.CompanionTheory.TyFin.CuspVan.rankMap_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:17:01.223988+00:00
-- url     : https://prove2.me/theorems/2e4048c8-d879-4313-af7d-2c5ead0e04e4
-- title:
--   Cusp Van: rank Map surj
-- statement:
--   The Cusp Van construction uses the rank Map surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalVanishing.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalVanishing.lean#L88-L95

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_3c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.CuspVan
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.TyFin.CuspVan.rankMap_surj {κ : Type} [Fintype κ] {s : ℕ} (β : κ → Fin s) :
    Function.Surjective (rankMap β) := by sorry
