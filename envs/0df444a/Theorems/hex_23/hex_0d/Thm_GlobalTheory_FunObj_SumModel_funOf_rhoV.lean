-- Prove2me | Theorems.hex_23.hex_0d.Thm_GlobalTheory_FunObj_SumModel_funOf_rhoV
-- name    : GlobalTheory.FunObj.SumModel.funOf_rhoV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:08.327214+00:00
-- url     : https://prove2.me/theorems/230dd6c8-82b7-5e89-9018-50385a1ba643
-- title:
--   Sum Model: fun Of rho V
-- statement:
--   The Sum Model construction uses the fun Of rho V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FrameSignSimple.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FrameSignSimple.lean#L40-L44

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.FunObj.SumModel.funOf_rhoV {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* ℂ) (σ : ι → DomWeight n)
    (γ : GL (Fin n) E) (F : VV ℂ σ) :
    funOf σ (rhoK σ (embGL emb γ) F) = rhoK (fun τ => (σ τ).dual) (invTrK (embGL emb γ)) (funOf σ F) := by sorry
