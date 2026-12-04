-- Prove2me | Theorems.hex_3c.hex_c7.Thm_GlobalTheory_ParahoricPure_lowZero_iff
-- name    : GlobalTheory.ParahoricPure.lowZero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:43:09.837532+00:00
-- url     : https://prove2.me/theorems/3cc7a3a0-af64-52dc-9729-7b8cfcd3a808
-- title:
--   Parahoric Pure: low Zero iff
-- statement:
--   The Parahoric Pure construction uses the low Zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L212-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L212-L224

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure

theorem GlobalTheory.ParahoricPure.lowZero_iff {κ : Type} [Zero κ] {r t : ℕ} (y : Matrix (Fin (r + t)) (Fin r) κ) :
    LowZero r y ↔ Matrix.toRows₂ (y.submatrix finSumFinEquiv id) = 0 := by sorry
