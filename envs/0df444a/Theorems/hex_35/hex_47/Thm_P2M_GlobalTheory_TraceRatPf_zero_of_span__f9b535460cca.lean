-- Prove2me | Theorems.hex_35.hex_47.Thm_P2M_GlobalTheory_TraceRatPf_zero_of_span__f9b535460cca
-- name    : P2M_GlobalTheory_TraceRatPf_zero_of_span__f9b535460cca
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:07:50.598517+00:00
-- url     : https://prove2.me/theorems/35473f10-e0d2-58d6-bd0a-9099bc4358d1
-- title:
--   P2 M Global Theory Trace Rat Pf zero of span  f9b535460cca: P2 M Global Theory Trace Rat Pf zero of span  f9b535460cca
-- statement:
--   The P2 M Global Theory Trace Rat Pf zero of span  f9b535460cca construction uses the P2 M Global Theory Trace Rat Pf zero of span  f9b535460cca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelTraceAlgebraicAtLowestTypes.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelTraceAlgebraicAtLowestTypes.lean#L24-L53

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_61.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTranslatesEqTop
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleThetaSeriesKEquivariantLowestType
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelTraceAlgebraicAtLowestTypes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.BigTop GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Classical
open GlobalTheory GlobalTheory.TraceRatPf

theorem P2M_GlobalTheory_TraceRatPf_zero_of_span__f9b535460cca {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module ℂ (L j)]
    {X : Type} [AddCommGroup X] [Module ℂ X] (F : MultilinearMap ℂ L X) (v₀ : ∀ j, L j) (P : ∀ j, L j → Prop)
    (hspan : ∀ j, Submodule.span ℂ {u | P j u} = ⊤)
    (hstep : ∀ (v : ∀ j, L j) (j : ι) (u : L j), v j = v₀ j → P j u → F v = 0 → F (Function.update v j u) = 0)
    (h0 : F v₀ = 0) : ∀ v, F v = 0 := by sorry

alias «GlobalTheory».«TraceRatPf».«zero_of_span'» := P2M_GlobalTheory_TraceRatPf_zero_of_span__f9b535460cca
