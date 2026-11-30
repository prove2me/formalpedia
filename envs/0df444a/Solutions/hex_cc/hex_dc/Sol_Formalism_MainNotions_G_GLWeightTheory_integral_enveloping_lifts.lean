-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.integral_enveloping_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:38:01.404314+00:00
-- url     : https://prove2.me/submissions/c9d8f196-84fe-4e56-9ad7-f14ffdc39735

import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice
import Theorems.hex_80.hex_60.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_operator
import Theorems.hex_1d.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_one
import Theorems.hex_74.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_mul
import Theorems.hex_8f.hex_e8.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_smul
import Theorems.hex_2b.hex_a1.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_sub
import Theorems.hex_ec.hex_fe.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_pow
import Theorems.hex_40.hex_e1.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_list_prod
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (W : Submodule K V) (hW : ∀ a b, ∀ z ∈ W, E a b z ∈ W)
    (u : Module.End K W) (hu : u ∈ UZmon (restrictOperators E W hW)) : ∃ u' ∈ UZmon E, IsRestrictionOfAlt W u u' := by
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, k, hab, rfl⟩ | ⟨a, k, rfl⟩
    · exact ⟨divPowE E a b k, Submonoid.subset_closure (Or.inl ⟨a, b, k, hab, rfl⟩),
        restriction_compat_smul _ (restriction_compat_pow (restriction_compat_operator E W hW a b) k)⟩
    · exact ⟨binomE E a k, Submonoid.subset_closure (Or.inr ⟨a, k, rfl⟩),
        restriction_compat_smul _ (restriction_compat_list_prod _ _ _ fun j =>
          restriction_compat_sub (restriction_compat_operator E W hW a a) (restriction_compat_smul _ (restriction_compat_one W)))⟩
  | one => exact ⟨1, Submonoid.one_mem _, restriction_compat_one W⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', hxc⟩ := hx
    obtain ⟨y', hy', hyc⟩ := hy
    exact ⟨x' * y', Submonoid.mul_mem _ hx' hy', restriction_compat_mul hxc hyc⟩
end Formalism.MainNotions.G.GLWeightTheory
