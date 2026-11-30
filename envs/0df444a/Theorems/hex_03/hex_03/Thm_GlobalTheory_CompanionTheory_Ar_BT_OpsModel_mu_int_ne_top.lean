-- Prove2me | Theorems.hex_03.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mu_int_ne_top
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mu_int_ne_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:43.776136+00:00
-- url     : https://prove2.me/theorems/03036df6-4a1f-5774-8025-71407af088d4
-- title:
--   Ops Model: mu int ne top
-- statement:
--   The Ops Model construction uses the mu int ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L114-L119

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mu_int_ne_top [Nontrivial T] : muOrder ℤ T ≠ ⊤ := by sorry
