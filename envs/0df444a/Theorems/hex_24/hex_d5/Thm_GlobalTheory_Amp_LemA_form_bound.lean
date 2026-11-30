-- Prove2me | Theorems.hex_24.hex_d5.Thm_GlobalTheory_Amp_LemA_form_bound
-- name    : GlobalTheory.Amp.LemA.form_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:15:57.602951+00:00
-- url     : https://prove2.me/theorems/24d541d3-d2a9-54ca-8e24-b94a781d4de5
-- title:
--   Lem A: form bound
-- statement:
--   The Lem A construction uses the form bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L206-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoFlagsGramNumberMulTopMinorNormLeTwoPow.lean#L206-L274

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {k r : ℕ}

theorem GlobalTheory.Amp.LemA.form_bound {z z' : Fin (2 * r + k + 1) → ℂ} {γ x : Mat k r} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hγ : γ ∈ GG k r) (hx : x ∈ GG k r) (hZ : IsUnit (Zm k r γ).det)
    (p : Ppos k r z z' γ x) (q : Ppos k r z' z γ⁻¹ (γ * x)) :
    ‖∑ a, ∑ b, ⟪(WithLp.toLp 2 (x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r a))) : EuclideanSpace ℂ _), p.1⟫_ℂ *
      starRingEnd ℂ ⟪(WithLp.toLp 2 ((γ * x)⁻¹ *ᵥ (γ⁻¹⁻¹ *ᵥ bvec (eI k r b))) : EuclideanSpace ℂ _), q.1⟫_ℂ *
      (Zm k r γ)⁻¹ᵀ a b‖ ≤ 2 * ‖p‖ * ‖q‖ := by sorry
