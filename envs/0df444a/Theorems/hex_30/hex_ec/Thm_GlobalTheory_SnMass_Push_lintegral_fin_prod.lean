-- Prove2me | Theorems.hex_30.hex_ec.Thm_GlobalTheory_SnMass_Push_lintegral_fin_prod
-- name    : GlobalTheory.SnMass.Push.lintegral_fin_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:02:33.538537+00:00
-- url     : https://prove2.me/theorems/30ec7f3f-f822-4ba7-9f1e-328773c5e1b0
-- title:
--   Push: lintegral fin prod
-- statement:
--   The Push construction uses the lintegral fin prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralFintypeProd.lean#L11-L31

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Push
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.SnMass.Push.lintegral_fin_prod {n : ℕ} {X : Fin n → Type}
    {mX : ∀ i, MeasurableSpace (X i)} {μ : (i : Fin n) → Measure (X i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → X i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by sorry
