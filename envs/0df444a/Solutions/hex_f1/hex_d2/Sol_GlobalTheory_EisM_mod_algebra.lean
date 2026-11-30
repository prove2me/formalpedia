-- Prove2me | solution 1 for GlobalTheory.EisM.mod_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:33.853711+00:00
-- url     : https://prove2.me/submissions/8fbebbde-543a-4d2f-87df-c4b4d12f9db2

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthAlgebraSlashStable
import Theorems.hex_81.hex_0c.Thm_GlobalTheory_EisM_mod_add
import Theorems.hex_7f.hex_46.Thm_GlobalTheory_EisM_mod_mul
import Theorems.hex_94.hex_af.Thm_GlobalTheory_EisM_mod_const
import Theorems.hex_0f.hex_dc.Thm_GlobalTheory_EisM_mod_slz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution : (∀ F G : ℍ → ℂ, Mod F → Mod G → Mod (fun τ => F τ + G τ) ∧ Mod (fun τ => F τ * G τ)) ∧ (∀ c : ℂ, Mod fun _ => c) ∧ (∀ (F : ℍ → ℂ) (k : ℕ) (δ : M2), 0 < δ.det → δ 1 0 = 0 → Mod F → Mod (slz k δ F)) :=
  ⟨fun F G hF hG => ⟨mod_add F G hF hG, mod_mul F G hF hG⟩, mod_const,
    fun F k δ hdet hc hF => mod_slz F k δ hdet hc hF⟩
end GlobalTheory.EisM
