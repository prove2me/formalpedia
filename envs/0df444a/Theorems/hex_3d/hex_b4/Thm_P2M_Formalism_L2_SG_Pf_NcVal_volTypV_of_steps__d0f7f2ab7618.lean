-- Prove2me | Theorems.hex_3d.hex_b4.Thm_P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of_steps__d0f7f2ab7618
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of_steps__d0f7f2ab7618
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:10.372265+00:00
-- url     : https://prove2.me/theorems/3db44bbe-ea05-5bf9-9a04-11abe217b6bd
-- title:
--   P2 M Formalism L2 SG Pf Nc Val vol Typ V of steps  d0f7f2ab7618: P2 M Formalism L2 SG Pf Nc Val vol Typ V of steps  d0f7f2ab7618
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val vol Typ V of steps  d0f7f2ab7618 construction uses the P2 M Formalism L2 SG Pf Nc Val vol Typ V of steps  d0f7f2ab7618 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolumeDeepCongruenceOfFubini.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolumeDeepCongruenceOfFubini.lean#L117-L121

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTSt
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of_steps__d0f7f2ab7618 (h : VolUHyp X u u' ψ → ∀ v, TypAt X v → VolUSteps X u u' ψ v) :
    VolTypV X u u' ψ := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«volTypV_of_steps'» := P2M_Formalism_L2_SG_Pf_NcVal_volTypV_of_steps__d0f7f2ab7618
