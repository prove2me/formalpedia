-- Prove2me | Theorems.hex_37.hex_b7.Thm_P2M_GlobalTheory_CuspGeneric_ColSplit_posM_zero__3b99e9fd85ef
-- name    : P2M_GlobalTheory_CuspGeneric_ColSplit_posM_zero__3b99e9fd85ef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:22.828281+00:00
-- url     : https://prove2.me/theorems/37b70364-b739-52ea-99e0-7c36c2e7a699
-- title:
--   P2 M Global Theory Cusp Generic Col Split pos M zero  3b99e9fd85ef: P2 M Global Theory Cusp Generic Col Split pos M zero  3b99e9fd85ef
-- statement:
--   The P2 M Global Theory Cusp Generic Col Split pos M zero  3b99e9fd85ef construction uses the P2 M Global Theory Cusp Generic Col Split pos M zero  3b99e9fd85ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PosMApplyNeZero.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PosMApplyNeZero.lean#L84-L85

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_7a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PosMApplyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.ColSplit
variable {R : Type} [CommRing R] {a : ℕ}

theorem P2M_GlobalTheory_CuspGeneric_ColSplit_posM_zero__3b99e9fd85ef {ι : Type} [Fintype ι] (p : ι → Fin a × Fin a) : posM p (0 : ι → R) = 0 := by sorry

alias «GlobalTheory».«CuspGeneric».«ColSplit».«posM_zero'» := P2M_GlobalTheory_CuspGeneric_ColSplit_posM_zero__3b99e9fd85ef
