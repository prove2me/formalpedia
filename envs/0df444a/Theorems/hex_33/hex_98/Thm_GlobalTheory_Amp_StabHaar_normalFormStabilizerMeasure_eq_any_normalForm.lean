-- Prove2me | Theorems.hex_33.hex_98.Thm_GlobalTheory_Amp_StabHaar_normalFormStabilizerMeasure_eq_any_normalForm
-- name    : GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_eq_any_normalForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:32:12.776997+00:00
-- url     : https://prove2.me/theorems/339806d0-c1c1-5a1f-95ad-3daa51764abe
-- title:
--   Stab Haar: normal Form Stabilizer Measure eq any normal Form
-- statement:
--   The Stab Haar construction uses the normal Form Stabilizer Measure eq any normal Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormStabilizerMeasureEqAnyNormalForm.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormStabilizerMeasureEqAnyNormalForm.lean#L11-L35

import Mathlib
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
import Definitions.hex_1d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormStabilizerMeasureEqAnyNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar

theorem GlobalTheory.Amp.StabHaar.normalFormStabilizerMeasure_eq_any_normalForm : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (n₁ n₂ g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ) (μR : Measure (Mt k r)), n₁ ∈ Nset k r → n₂ ∈ Nset k r → IsNormal0 k r hj β c z z' g₀ → IsNormalFormStabilizerMeasure k r hj z z' (n₁ * g₀ * n₂) 1 μR → μR = (lebR0 k r j β).map (conjM n₂⁻¹) ∧ SigmaFinite (lebR0 k r j β) := by sorry
