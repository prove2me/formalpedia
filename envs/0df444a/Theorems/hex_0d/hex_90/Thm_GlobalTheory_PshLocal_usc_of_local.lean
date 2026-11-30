-- Prove2me | Theorems.hex_0d.hex_90.Thm_GlobalTheory_PshLocal_usc_of_local
-- name    : GlobalTheory.PshLocal.usc_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:12.252162+00:00
-- url     : https://prove2.me/theorems/0d909f0c-6998-5200-955c-a02577d42e4d
-- title:
--   Psh Local: usc of local
-- statement:
--   The Psh Local construction uses the usc of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPshOfLocallyIsPsh.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPshOfLocallyIsPsh.lean#L13-L20

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshOfLocallyIsPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PshLocal
open ReciprocityTheory.AnForm.A Metric Filter Topology Set

theorem GlobalTheory.PshLocal.usc_of_local {D : ℕ} (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ)
    (h : ∀ z ∈ U, ∃ V : Set (Fin D → ℂ), IsOpen V ∧ z ∈ V ∧ UpperSemicontinuousOn φ V) :
    ∀ z ∈ U, UpperSemicontinuousAt φ z := by sorry
