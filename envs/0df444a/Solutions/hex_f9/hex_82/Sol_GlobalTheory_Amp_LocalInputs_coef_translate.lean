-- Prove2me | solution 1 for GlobalTheory.Amp.LocalInputs.coef_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:28.11814+00:00
-- url     : https://prove2.me/submissions/4d826ed1-d5c7-4b06-b35f-400671225848

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
import Definitions.hex_df.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocInOfUniqOfDecLow
import Theorems.hex_08.hex_2b.Thm_GlobalTheory_Amp_LocalInputs_hpk_det
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LocalInputs
namespace GlobalTheory.Amp.LocalInputs
theorem _root_.solution {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {a b g : Mat k r} (ha : a ∈ GG k r)
    (hb : b ∈ GG k r) (hg : g ∈ GG k r) (u v : H) :
    coef σ (σ a u) (σ b v) g = coef σ u v (b⁻¹ * g * a) := by
  obtain ⟨-, hmul, hinv⟩ := uHGroup _ _ (hpk_det k r)
  have hx : b⁻¹ * g * a ∈ GG k r := hmul _ (hmul _ (hinv b hb).2 _ hg) _ ha
  have e : g * a = b * (b⁻¹ * g * a) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (hinv b hb).1, Matrix.one_mul]
  have e2 : σ g (σ a u) = σ b (σ (b⁻¹ * g * a) u) := by
    have h1 := hσ.1.2 g hg a ha
    have h2 := hσ.1.2 b hb _ hx
    rw [← e, h1] at h2
    exact congrArg (fun T : H →L[ℂ] H => T u) h2
  unfold coef
  rw [e2]
  exact (LinearIsometry.mk (σ b : H →ₗ[ℂ] H) (hσ.2.1 b hb)).inner_map_map v _
end GlobalTheory.Amp.LocalInputs
