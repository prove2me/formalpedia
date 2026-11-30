-- Prove2me | Theorems.hex_16.hex_92.Thm_GlobalTheory_ColumnForm_isHermPair_self
-- name    : GlobalTheory.ColumnForm.isHermPair_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:17:36.464707+00:00
-- url     : https://prove2.me/theorems/16927e60-7629-5a3a-82bb-73f48778941d
-- title:
--   Column Form: is Herm Pair self
-- statement:
--   The Column Form construction uses the is Herm Pair self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermPairSelf.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsHermPairSelf.lean#L45-L51

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ColumnForm
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}

theorem GlobalTheory.ColumnForm.isHermPair_self {G : Type} [Group G] {π : Representation ℂ G V} (h : IsUnitarisable π) : IsHermPair π π := by sorry
