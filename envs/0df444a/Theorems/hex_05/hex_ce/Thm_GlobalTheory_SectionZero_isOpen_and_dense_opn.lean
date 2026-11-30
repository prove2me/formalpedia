-- Prove2me | Theorems.hex_05.hex_ce.Thm_GlobalTheory_SectionZero_isOpen_and_dense_opn
-- name    : GlobalTheory.SectionZero.isOpen_and_dense_opn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:02.503822+00:00
-- url     : https://prove2.me/theorems/05ce3a89-e629-5c5f-bbfa-82203ca5739e
-- title:
--   Section Zero: is Open and dense opn
-- statement:
--   The Section Zero construction uses the is Open and dense opn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L46-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryComplementOpenDense.lean#L46-L73

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.SectionZero
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.SectionZero.isOpen_and_dense_opn : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y]
    (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (L : ReciprocityTheory.AnForm.M.LocPot Y) (s : Y → Y → ℂ)
    (m : ℕ) (W : Fin m → Set Y), GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.IsBoundary A L s W →
    IsOpen (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) ∧ Dense (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) := by sorry
