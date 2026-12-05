-- Prove2me | Theorems.hex_39.hex_8b.Thm_GlobalTheory_ExportSeries_DeltaExtremal_eval_extremal
-- name    : GlobalTheory.ExportSeries.DeltaExtremal.eval_extremal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:14:45.236013+00:00
-- url     : https://prove2.me/theorems/398b45e3-b799-5b93-b15b-b1ad825933cd
-- title:
--   Delta Extremal: eval extremal
-- statement:
--   The Delta Extremal construction uses the eval extremal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockMinorProductEqSignDualWeylExtremalVector.lean#L153-L162

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVector
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.ExportSeries.DeltaExtremal.eval_extremal (lam : D.what₂.Tau → DomWeight n) (y : GLR D n) (τ : D.what₂.Tau) :
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun v : D.what₂.Tau × Fin n × Fin n => (y v.1).val v.2.1 v.2.2)
      (Formalism.GradedWeylDivisibility.blockEmb ℂ τ (extremal ℂ n (lam τ))) =
    ∏ s : Fin n, lead (y τ).val (s + 1) ^ ((lam τ).natW s - Formalism.GradedWeylDivisibility.nuNext (lam τ).natW s) := by sorry
