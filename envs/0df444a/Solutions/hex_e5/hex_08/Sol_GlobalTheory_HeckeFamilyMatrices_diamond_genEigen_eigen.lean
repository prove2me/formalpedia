-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.diamond_genEigen_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:34.297326+00:00
-- url     : https://prove2.me/submissions/d565034b-542f-44f4-9e50-5e3016aceb1a

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen
import Theorems.hex_11.hex_e0.Thm_GlobalTheory_HeckeFamilyMatrices_SsD_DdF_eq
import Theorems.hex_7a.hex_78.Thm_GlobalTheory_HeckeFamilyMatrices_SsD_exists_pow_mem
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_HeckeFamilyMatrices_SsD_eigen_of_pow_fix
import Theorems.hex_44.hex_2a.Thm_GlobalTheory_HeckeFamilyMatrices_SsD_slashEnd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
open GlobalTheory.HeckeFamilyMatrices.SsD
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → ∀ (d : ZMod N) (σ : SL(2, ℤ)), IsDiam N l d σ →
  ∀ (f : ModularForm (Lev N l) (k : ℤ)) (c : ℂ) (n : ℕ), (fun F => DdF (k : ℤ) σ F - c • F)^[n] ⇑f = 0 → DdF (k : ℤ) σ ⇑f = c • ⇑f := by
  intro N l k hN hl _ _ d σ _ f c n hn
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI : (Lev N l).FiniteIndex := by unfold Lev; infer_instance
  obtain ⟨m, hm, hmem⟩ := exists_pow_mem (Lev N l) σ
  have hfix : (slashEnd (k : ℤ) σ ^ m) ⇑f = ⇑f := by
    rw [slashEnd_pow]
    exact SlashInvariantForm.slash_action_eqn f _ ⟨_, hmem, rfl⟩
  have hE : ⇑(slashEnd (k : ℤ) σ - c • LinearMap.id : Module.End ℂ (ℍ → ℂ)) = fun F => DdF (k : ℤ) σ F - c • F := by
    funext F
    simp [slashEnd, DdF_eq]
  have h2 : ((slashEnd (k : ℤ) σ - c • LinearMap.id : Module.End ℂ (ℍ → ℂ)) ^ n) ⇑f = 0 := by
    rw [Module.End.pow_apply, hE]
    exact hn
  have := eigen_of_pow_fix _ hm _ c n hfix h2
  simpa [slashEnd, DdF_eq] using this
end GlobalTheory.HeckeFamilyMatrices
