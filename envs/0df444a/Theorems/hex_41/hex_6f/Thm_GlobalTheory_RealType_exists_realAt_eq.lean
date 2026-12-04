-- Prove2me | Theorems.hex_41.hex_6f.Thm_GlobalTheory_RealType_exists_realAt_eq
-- name    : GlobalTheory.RealType.exists_realAt_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:47.535471+00:00
-- url     : https://prove2.me/theorems/416f20f4-a374-5173-afb3-73481c5970b6
-- title:
--   Real Type: exists real At eq
-- statement:
--   The Real Type construction uses the exists real At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsRealFnNeZero.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsRealFnNeZero.lean#L148-L150

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {U : Set T} (θ : InfFam D) (N : Std G U) (X : Node)
variable {X}
variable (Λ : Module.Dual ℂ (VV ℂ (wt G X))) (V : FinPt G X → VV ℂ (wt G X))
variable {θ} (hθ : IsInfFam θ)
include hθ

theorem GlobalTheory.RealType.exists_realAt_eq (hX : DefNode D.R.m X) (u : D.what₂.Tau → GL (Fin (G.V X).rank) ℂ)
    (hu : ∀ τ, (u τ).1 ∈ Matrix.unitaryGroup (Fin (G.V X).rank) ℂ) : ∃ k : GinfC (G.V X), realAt θ N X k = u := by sorry
