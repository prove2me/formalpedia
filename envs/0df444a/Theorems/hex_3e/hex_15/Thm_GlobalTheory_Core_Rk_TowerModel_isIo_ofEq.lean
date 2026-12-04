-- Prove2me | Theorems.hex_3e.hex_15.Thm_GlobalTheory_Core_Rk_TowerModel_isIo_ofEq
-- name    : GlobalTheory.Core.Rk.TowerModel.isIo_ofEq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:57:03.491126+00:00
-- url     : https://prove2.me/theorems/3e15cd53-39e3-5a66-af6f-ac396f1c6423
-- title:
--   Tower Model: is Io of Eq
-- statement:
--   The Tower Model construction uses the is Io of Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/OntoOfSurjectiveDescents.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/OntoOfSurjectiveDescents.lean#L176-L181

import Mathlib
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepsOnto
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OntoOfSurjectiveDescents
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TowerModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.Core.Rk.TowerModel.isIo_ofEq {G H S Sinf Ds Dt : Type} [MeasurableSpace H] [AddCommGroup Sinf] [Module ℂ Sinf] [AddCommGroup Ds] [Module ℂ Ds]
    [AddCommGroup Dt] [Module ℂ Dt] {ν : Measure H} {𝓕 : Set H} {th : G → H → S → ℂ} {pt : Sinf → S}
    {It : Sinf →ₗ[ℂ] Ds →ₗ[ℂ] Dt} {C C' : Submodule ℂ (Ds →ₗ[ℂ] (H → ℂ))} {Ct : Submodule ℂ (Dt →ₗ[ℂ] (G → ℂ))}
    {io : C →ₗ[ℂ] Ct} (e : C' = C) (h : Lift.IsIo ν 𝓕 th pt It C Ct io) :
    Lift.IsIo ν 𝓕 th pt It C' Ct (io ∘ₗ (LinearEquiv.ofEq _ _ e).toLinearMap) := by sorry
