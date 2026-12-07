-- Prove2me | Theorems.hex_09.hex_c1.Thm_GlobalTheory_UnrTate_exists_uniformizer_unit_off
-- name    : GlobalTheory.UnrTate.exists_uniformizer_unit_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:54.811357+00:00
-- url     : https://prove2.me/theorems/09c16daf-3bab-5db7-ad7b-e7e8ac1b517a
-- title:
--   Unr Tate: exists uniformizer unit off
-- statement:
--   The Unr Tate construction uses the exists uniformizer unit off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnits.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderExistsUnits.lean#L15-L36

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_ae.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
open Classical

theorem GlobalTheory.UnrTate.exists_uniformizer_unit_off {E : Type} [Field E] [NumberField E] (S : Finset (HeightOneSpectrum (𝓞 E)))
    (w₀ : HeightOneSpectrum (𝓞 E)) :
    ∃ y : 𝓞 E, ∀ w ∈ S, w.intValuation y = WithZero.exp (if w = w₀ then (-1 : ℤ) else 0) := by sorry
