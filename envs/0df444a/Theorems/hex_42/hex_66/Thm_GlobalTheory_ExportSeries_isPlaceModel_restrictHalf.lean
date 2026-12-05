-- Prove2me | Theorems.hex_42.hex_66.Thm_GlobalTheory_ExportSeries_isPlaceModel_restrictHalf
-- name    : GlobalTheory.ExportSeries.isPlaceModel_restrictHalf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:46:14.55161+00:00
-- url     : https://prove2.me/theorems/4266aa82-a427-5c22-b180-af02cea94e28
-- title:
--   Export Series: is Place Model restrict Half
-- statement:
--   The Export Series construction uses the is Place Model restrict Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VacuumVectorDropAuxiliaryPlaces.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VacuumVectorDropAuxiliaryPlaces.lean#L21-L25

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_68.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompRestrictToHalfLatticeIndicatorStatement
import Definitions.hex_62.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotentStatement
import Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLatticeStatement
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCompletedLatticeOfFrameMatrixIntegralStatement
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubsetStatement
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Classical
open GlobalTheory GlobalTheory.ExportSeries
open GlobalTheory.PlaceModel
variable {D : D7}

theorem GlobalTheory.ExportSeries.isPlaceModel_restrictHalf {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {Λ : AddSubgroup (WO S T)}
    {f₀ : WO S T → ℂ} {a' b : AE D} {T₀ : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} (ha : a' * a' = a') (hb : b * b = b)
    (hab : a' * b = 0) (hΛ : ∀ e : AE D, e * e = e → ∀ u ∈ Λ, e • u ∈ Λ)
    (hT : IsPlaceModel ψ (symplO S T) (heisO ψ S T) (a' + b) Λ 1 f₀ T₀) :
    IsPlaceModel ψ (symplO S T) (heisO ψ S T) a' Λ 1 f₀ (T₀ ∘ₗ restrictHalf a' b Λ) := by sorry
