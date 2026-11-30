-- Prove2me | solution 1 for Formalism.L2.NCov.finite_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:10.574813+00:00
-- url     : https://prove2.me/submissions/a8b909f4-812f-4cf0-8f51-85bb5911d1f0

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_31.hex_13.Thm_Formalism_L2_NCov_exists_finset_pts
import Theorems.hex_72.hex_fb.Thm_Formalism_L2_NCov_exists_pt_of_isMaximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2 Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O]
variable {S : Set (End K V)}
namespace Formalism.L2.NCov
theorem _root_.solution [FiniteDimensional K V] (hinj : Function.Injective (algebraMap O K))
    (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (hsplit : ∀ a ∈ S, ⨆ μ, a.maxGenEigenspace μ = ⊤)
    (hint : ∀ a ∈ S, ∀ μ, a.maxGenEigenspace μ ≠ ⊥ → μ ∈ (algebraMap O K).range) :
    {𝔪 : Ideal (Algebra.adjoin O S) | 𝔪.IsMaximal}.Finite := by
  classical
  obtain ⟨F, hF, -⟩ := exists_finset_pts hinj hS hsplit hint
  refine (F.finite_toSet.image cls).subset ?_
  intro 𝔪 h𝔪
  obtain ⟨ψ, hW, rfl⟩ := exists_pt_of_isMaximal hinj hS hsplit hint 𝔪 h𝔪
  exact ⟨ψ, hF ψ hW, rfl⟩
end Formalism.L2.NCov
