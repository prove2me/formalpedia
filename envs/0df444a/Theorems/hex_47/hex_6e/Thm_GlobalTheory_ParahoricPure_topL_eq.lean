-- Prove2me | Theorems.hex_47.hex_6e.Thm_GlobalTheory_ParahoricPure_topL_eq
-- name    : GlobalTheory.ParahoricPure.topL_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:43:25.934155+00:00
-- url     : https://prove2.me/theorems/476e101f-1d0a-577b-bfcd-fd8c2cc469da
-- title:
--   Parahoric Pure: top L eq
-- statement:
--   The Parahoric Pure construction uses the top L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L226-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L226-L231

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

theorem GlobalTheory.ParahoricPure.topL_eq {κ : Type} [Zero κ] {r t : ℕ} (y : Matrix (Fin (r + t)) (Fin r) κ) :
    topL r y = Matrix.toRows₁ (y.submatrix finSumFinEquiv id) := by sorry
