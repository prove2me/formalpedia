-- Prove2me | Theorems.hex_1a.hex_1b.Thm_GlobalTheory_SchrLocConst_isLocallyConstant_schr
-- name    : GlobalTheory.SchrLocConst.isLocallyConstant_schr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:02.483847+00:00
-- url     : https://prove2.me/theorems/1a1b984f-4b29-564f-8080-c5b4a23c4aca
-- title:
--   Schr Loc Const: is Locally Constant schr
-- statement:
--   The Schr Loc Const construction uses the is Locally Constant schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L20-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorIdeleConstant.lean#L20-L51

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.SchrLocConst
open scoped GlobalTheory.VacAny

theorem GlobalTheory.SchrLocConst.isLocallyConstant_schr {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ)
    (v : Pl F) {κ : Type} [Fintype κ] {φ : (κ → Fv F v) → ℂ} (hφ : φ ∈ SB (κ → Fv F v)) :
    IsLocallyConstant fun w : (κ → Fv F v) × (κ → Fv F v) => schr (GlobalTheory.LatVac.psiAt ψ v) w φ := by sorry
