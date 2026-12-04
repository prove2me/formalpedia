-- Prove2me | solution 1 for GlobalTheory.TypeSum.hasTypeAll_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:05.277301+00:00
-- url     : https://prove2.me/submissions/af5119af-a699-4155-97b7-22a164f862c0

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_82.hex_e1.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsTypeAtCentral
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeTransport
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_5f.hex_4e.Thm_GlobalTheory_TypeSum_IsExpn_sobCont
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_TypeSum_sobNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeSum
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.TypeSum
theorem _root_.solution {Lie Gs : Set (Mx n)} {f : Mx n → ℂ} : HasTypeAll Lie Gs σ f ↔
    ∃ v : ℕ → H, (∀ i, SmoothVec Lie σ (v i)) ∧ ∃ ℓ : ℕ → (H →ₗ[ℂ] ℂ), (∀ i, Sobolev₂ Lie σ (ℓ i)) ∧
      (∃ (S : List (List (Mx n))) (C : ℕ → ℝ), (∀ l ∈ S, ∀ X ∈ l, X ∈ Lie) ∧
        (∀ i w, SmoothVec Lie σ w → ‖ℓ i w‖ ≤ C i * (S.map fun l => ‖l.foldr (dRep σ) w‖).sum) ∧
        (∀ S' : List (List (Mx n)), (∀ l ∈ S', ∀ X ∈ l, X ∈ Lie) →
          Summable (fun i => C i * (S'.map fun l => ‖l.foldr (dRep σ) (v i)‖).sum)) ∧
        (∃ B : Mx n → ℝ, Continuous B ∧ ∀ g ∈ Gs, ∀ w, SmoothVec Lie σ w →
          (S.map fun l => ‖l.foldr (dRep σ) (σ g w)‖).sum ≤ B g * (S.map fun l => ‖l.foldr (dRep σ) w‖).sum)) ∧
      ∀ g ∈ Gs, HasSum (fun i => ℓ i (σ g (v i))) (f g) := by
  constructor
  · rintro ⟨S, hS, hc, v, ℓ, C, e, eS⟩
    exact ⟨v, e.1, ℓ, e.sobCont hS, ⟨S, C, hS, e.2.2.1, eS, hc⟩, e.2.2.2.2⟩
  · rintro ⟨v, h1, ℓ, -, ⟨S, C, hS, h2, h3, hc⟩, h4⟩
    have hab : ∀ S', Words Lie S' → Summable (fun i => |C i| * sobNorm σ S' (v i)) := fun S' hS' =>
      (h3 S' hS').abs.congr fun i => by
        rw [abs_mul]
        exact congrArg _ (abs_of_nonneg (sobNorm_nonneg σ S' (v i)))
    refine ⟨S, hS, hc, v, ℓ, fun i => |C i|, ⟨h1, fun _ => abs_nonneg _, fun i w hw => (h2 i w hw).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sobNorm_nonneg σ S w)), hab S hS, h4⟩, hab⟩
end GlobalTheory.TypeSum
