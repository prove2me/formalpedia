-- Prove2me | Theorems.hex_43.hex_18.Thm_PositivityTheory_ThKW_Dbl_heis_delta
-- name    : PositivityTheory.ThKW.Dbl.heis_delta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:07:08.656478+00:00
-- url     : https://prove2.me/theorems/4318ded2-7911-5da9-b335-dc9f0bd5306a
-- title:
--   Dbl: heis delta
-- statement:
--   The Dbl construction uses the heis delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SymplOHFNegNeg.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SymplOHFNegNeg.lean#L57-L64

import Mathlib
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_22.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_DoubledTargetWeilTransportRestrictFirstFactorImp
import Definitions.hex_73.hex_a4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ThetaFunctionHeisenbergInvariant
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Dbl
open Formalism.IndefR.DatumF GlobalTheory.DblTargetDelta GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
  {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}

theorem PositivityTheory.ThKW.Dbl.heis_delta {ψ : AddChar (AF F) ℂ} (hψ : ∀ a, ‖ψ a‖ = 1) (w : WOF F E nS (nT + nT))
    (f₁ f₂ : WOF F E nS nT → ℂ) :
    heisOF σ JS (dblG JT) ξ₀ ψ w (deltaT f₁ f₂) =
      deltaT (heisOF σ JS JT ξ₀ ψ (topR w) f₁) (heisOF σ JS JT ξ₀ ψ (-botR w) f₂) := by sorry
