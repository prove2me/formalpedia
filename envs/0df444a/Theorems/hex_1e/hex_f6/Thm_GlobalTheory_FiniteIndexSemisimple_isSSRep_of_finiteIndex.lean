-- Prove2me | Theorems.hex_1e.hex_f6.Thm_GlobalTheory_FiniteIndexSemisimple_isSSRep_of_finiteIndex
-- name    : GlobalTheory.FiniteIndexSemisimple.isSSRep_of_finiteIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:05.918938+00:00
-- url     : https://prove2.me/theorems/1ef6a2e5-469e-44df-bd54-107a349df6e0
-- title:
--   Finite Index Semisimple: is SSRep of finite Index
-- statement:
--   The Finite Index Semisimple construction uses the is SSRep of finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSSRepOfFiniteIndex.lean#L9-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSSRepOfFiniteIndex.lean#L9-L83

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSSRepOfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
noncomputable section
open GlobalTheory GlobalTheory.FiniteIndexSemisimple

theorem GlobalTheory.FiniteIndexSemisimple.isSSRep_of_finiteIndex {Γ k : Type} [Group Γ] [Field k] [CharZero k] {n : ℕ} (r : Γ →* GL (Fin n) k)
    (N : Subgroup Γ) [N.FiniteIndex] (h : IsSSRep (r.comp N.subtype)) : IsSSRep r := by sorry
