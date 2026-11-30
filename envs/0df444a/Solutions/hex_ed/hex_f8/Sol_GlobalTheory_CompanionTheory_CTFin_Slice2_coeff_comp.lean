-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.coeff_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:29:14.783734+00:00
-- url     : https://prove2.me/submissions/0317435e-8bef-4835-af36-a1c75d27b95a

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E (r + s)) W)
    (κ : Kinf E (r + s)) {c : Kinf E (r + s) → ℂ} (hc : c ∈ GlobalTheory.Published.AutFin.coeffSpan ρ) :
    (fun k => c (levK E r s k * κ)) ∈ GlobalTheory.Published.AutFin.coeffSpan (ρ.comp (levK E r s)) := by
  let T : (Kinf E (r + s) → ℂ) →ₗ[ℂ] (Kinf E s → ℂ) := LinearMap.funLeft ℂ ℂ (fun k => levK E r s k * κ)
  have hle : GlobalTheory.Published.AutFin.coeffSpan ρ ≤ (GlobalTheory.Published.AutFin.coeffSpan (ρ.comp (levK E r s))).comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ℓ, w, rfl⟩
    refine Submodule.subset_span ⟨ℓ, ρ κ w, funext fun k => ?_⟩
    change ℓ (ρ (levK E r s k * κ) w) = ℓ (ρ (levK E r s k) (ρ κ w))
    rw [map_mul, Module.End.mul_apply]
  exact hle hc
end GlobalTheory.CompanionTheory.CTFin.Slice2
