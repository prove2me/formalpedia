-- Prove2me | Theorems.hex_21.hex_12.Thm_GlobalTheory_FourierLocBij_translate_fourier
-- name    : GlobalTheory.FourierLocBij.translate_fourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:50:32.996476+00:00
-- url     : https://prove2.me/theorems/21128802-db69-58fb-b7f9-f859bb7a52ce
-- title:
--   Fourier Loc Bij: translate fourier
-- statement:
--   The Fourier Loc Bij construction uses the translate fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierBijOnSchwartzBruhatFinitePlace.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierBijOnSchwartzBruhatFinitePlace.lean#L24-L31

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzFourierTransformPiSurjectiveSchwartzBruh
import Definitions.hex_28.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSelfDualOfHasConductor
import Definitions.hex_bb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierBijOnSchwartzBruhatFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.FourierLocBij
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FourierLocBij.translate_fourier [MeasurableSpace k] [BorelSpace k] (ψ : AddChar k Circle) {κ : Type} [Fintype κ]
    (m : Measure (κ → k)) [m.IsAddRightInvariant] (φ : (κ → k) → ℂ) (a y : κ → k) :
    ∫ x, φ (x + a) * (ψ (x ⬝ᵥ y) : ℂ) ∂m = (ψ (-(a ⬝ᵥ y)) : ℂ) * ∫ x, φ x * (ψ (x ⬝ᵥ y) : ℂ) ∂m := by sorry
