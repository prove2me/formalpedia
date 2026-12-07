-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish.th_eq_zero_of_large_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:51:20.385423+00:00
-- url     : https://prove2.me/submissions/75c2a316-7888-4dee-b093-c913141bbab6

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_18.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleEqNormModuleStatement
import Definitions.hex_79.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBoundedOnCompactStatement
import Definitions.hex_33.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionBoundedLargeNorm
import Theorems.hex_24.hex_7d.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_exists_compact
import Theorems.hex_48.hex_47.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_mem_of_Psi_ne
import Theorems.hex_44.hex_cb.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_cont_f
import Theorems.hex_1e.hex_64.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_mod_mul
import Theorems.hex_6a.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_exists_term
import Theorems.hex_fd.hex_c0.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_entry_ne
import Theorems.hex_b2.hex_a5.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Vanish_coe_eq
import Theorems.hex_af.hex_40.Thm_GlobalTheory_T_idele_module_bounded_on_compact
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_T_idele_module_eq_norm_module
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
open GlobalTheory.CompanionTheory.SW.WBox (cK)
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (J : Matrix (Fin 1) (Fin 1) E), IsHermND σ J → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (S : Finset (HeightOneSpectrum (𝓞 F))) (φ : (Fin 1 → Fin 1 → Ainf F ⊗[F] E) → ℝ) (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)), IsTest σ J b S φ A → ∃ R : ℝ, ∀ (y : (AF F ⊗[F] E)ˣ) (n : (AF F)ˣ), IsNm σ y n → R < md n → Th φ A y = 0 := by
  intro F E _ _ _ _ _ σ hcm J hJ d b S φ A hT
  obtain ⟨K, hK, hmem⟩ := exists_compact σ hcm J b S φ A hT
  obtain ⟨R, hR⟩ := GlobalTheory.T.idele_module_bounded_on_compact E _ (hK.image (cont_f (F := F) (E := E)))
  refine ⟨R, fun y n hn hlt => ?_⟩
  by_contra hne
  obtain ⟨X, hX0, hX⟩ := exists_term φ A y hne
  obtain ⟨h1, h2⟩ := mem_of_Psi_ne φ A _ hX
  have hYK := hmem _ h1 h2
  have ht := entry_ne hX0
  have hle := hR (GroundTheory.BlockD.ThmBHecke.ideleEquiv F E (y * ofE (Units.mk0 _ ht)))
    (by rw [coe_eq]; exact ⟨_, hYK, rfl⟩)
  rw [mod_mul, GlobalTheory.T.idele_module_eq_norm_module F E σ hcm y n hn] at hle
  exact absurd hle (not_le.2 hlt)
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
