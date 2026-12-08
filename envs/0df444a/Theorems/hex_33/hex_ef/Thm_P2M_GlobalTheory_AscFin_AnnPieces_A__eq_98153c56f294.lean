-- Prove2me | Theorems.hex_33.hex_ef.Thm_P2M_GlobalTheory_AscFin_AnnPieces_A__eq_98153c56f294
-- name    : P2M_GlobalTheory_AscFin_AnnPieces_A__eq_98153c56f294
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:01:17.272303+00:00
-- url     : https://prove2.me/theorems/33efa728-eac4-5e16-b3cc-3ab65e2f4fdc
-- title:
--   P2 M Global Theory Asc Fin Ann Pieces A  eq 98153c56f294: P2 M Global Theory Asc Fin Ann Pieces A  eq 98153c56f294
-- statement:
--   The P2 M Global Theory Asc Fin Ann Pieces A  eq 98153c56f294 construction uses the P2 M Global Theory Asc Fin Ann Pieces A  eq 98153c56f294 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOZeroRight.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplOZeroRight.lean#L117-L120

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_8b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplOZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.AnnPieces
variable {D : D7} {V V₀ W W₀ : HSp D} {ρ σ : ℕ} (d : HypDec V V₀ ρ) (ψ : AddChar (AF D.host.F) ℂ) (Γ : AddSubgroup (WO V W))
variable {d ψ Γ}

theorem P2M_GlobalTheory_AscFin_AnnPieces_A__eq_98153c56f294 (dW : HypDec W W₀ σ) (Γ₂ : AddSubgroup (WO V W)) :
    (piecesOf d dW ψ Γ Γ₂).A₂ = annY d ψ Γ := by sorry

alias «GlobalTheory».«AscFin».«AnnPieces».«A₂_eq» := P2M_GlobalTheory_AscFin_AnnPieces_A__eq_98153c56f294
