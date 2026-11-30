-- Prove2me | solution 1 for PositivityTheory.KB.sBridge_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:57:50.695377+00:00
-- url     : https://prove2.me/submissions/c2000b1c-17de-4712-a565-8b3191d4169a

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_66.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ThEqZeroIff
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
import Definitions.hex_cb.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_SBridgeOf
import Theorems.hex_ce.hex_fb.Thm_PositivityTheory_KB_NaturalTheta_Dz_Dz
import Theorems.hex_df.hex_5b.Thm_PositivityTheory_KB_NaturalTheta_Dz_eq_bdZ
import Theorems.hex_5d.hex_54.Thm_PositivityTheory_KB_NaturalTheta_bd_eC
import Theorems.hex_b0.hex_9a.Thm_PositivityTheory_KB_NaturalTheta_cmap_eC
import Theorems.hex_a4.hex_c8.Thm_PositivityTheory_KB_NaturalTheta_pz_eq_zero_iff
import Theorems.hex_13.hex_ba.Thm_PositivityTheory_KB_NaturalTheta_pz_natural
import Theorems.hex_d9.hex_03.Thm_PositivityTheory_KB_NaturalTheta_pz_surjective
import Theorems.hex_65.hex_d5.Thm_PositivityTheory_KB_NaturalTheta_th_eq_zero_iff
import Theorems.hex_ca.hex_4b.Thm_PositivityTheory_KB_NaturalTheta_th_natural
import Theorems.hex_ae.hex_aa.Thm_PositivityTheory_KB_NaturalTheta_th_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open NaturalTheta
namespace PositivityTheory.KB
theorem _root_.solution : SBridge := by
  intro k
  have h0 : ∀ (G : Type) [Group G] (m : ℕ),
      bd G m ∘ₗ (eC G (m + 1)).toLinearMap = (eC G m).toLinearMap ∘ₗ (Dz G m).baseChange ℝ :=
    fun G _ m => by rw [Dz_eq_bdZ]; exact bd_eC G m
  refine ⟨fun G _ => th (Dz G k) (pz G k) (eC G (k + 1)) (eC G k) (bd G k) (h0 G k), ?_, ?_, ?_⟩
  · intro G _
    exact th_surjective _ _ _ _ _ (pz_surjective G k) _
  · intro G _ z
    exact th_eq_zero_iff (Dz G (k + 1)) (Dz G k) (pz G k) (eC G (k + 2)) (eC G (k + 1)) (eC G k)
      (bd G (k + 1)) (bd G k) (Dz_Dz G k) (pz_eq_zero_iff G k) (pz_surjective G k) (h0 G (k + 1))
      (h0 G k) z
  · intro G H _ _ f z z' hz
    exact th_natural _ _ _ _ _ _ _ _ _ _ (h0 G k) (h0 H k) _ _ _ (cmap_eC G f (k + 1))
      (map_mem_ker k f) (pz_natural k f) z z' hz
end PositivityTheory.KB
