-- Prove2me | Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
-- name    : GlobalTheory.LastSteps.Good.mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:18.640359+00:00
-- url     : https://prove2.me/theorems/05500654-ebc0-5cf3-adc0-bed2845f1efa
-- title:
--   Good: mul
-- statement:
--   The Good construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L156-L162

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)} {V W U : Type} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup U] [Module E U]

theorem GlobalTheory.LastSteps.Good.mul {H₁ : Set V} {Φ₁ : V → K} (h₁ : Good P H₁ Φ₁) {H₂ : Set U} {Φ₂ : U → K} (h₂ : Good P H₂ Φ₂) {H' : Set W}
    (T₁ : W → V) (T₂ : W → U) (hT₁ : ∀ x z, T₁ (x + (qOf P : E) • z) = T₁ x + (qOf P : E) • T₁ z)
    (hT₂ : ∀ x z, T₂ (x + (qOf P : E) • z) = T₂ x + (qOf P : E) • T₂ z) (hH : ∀ w, w ∈ H' ↔ T₁ w ∈ H₁ ∧ T₂ w ∈ H₂) :
    Good P H' fun w => Φ₁ (T₁ w) * Φ₂ (T₂ w) := by sorry
