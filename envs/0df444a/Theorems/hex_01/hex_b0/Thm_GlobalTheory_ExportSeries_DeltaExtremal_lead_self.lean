-- Prove2me | Theorems.hex_01.hex_b0.Thm_GlobalTheory_ExportSeries_DeltaExtremal_lead_self
-- name    : GlobalTheory.ExportSeries.DeltaExtremal.lead_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:14:44.948166+00:00
-- url     : https://prove2.me/theorems/01b0bd9c-f598-55b5-9916-840494a8de90
-- title:
--   Delta Extremal: lead self
-- statement:
--   The Delta Extremal construction uses the lead self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L17-L18

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DeltaExtremal

theorem GlobalTheory.ExportSeries.DeltaExtremal.lead_self {n : ℕ} (y : Matrix (Fin n) (Fin n) ℂ) : lead y n = y.det := by sorry
