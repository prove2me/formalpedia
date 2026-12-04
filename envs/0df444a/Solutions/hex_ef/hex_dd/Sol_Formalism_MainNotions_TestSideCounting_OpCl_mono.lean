-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.OpCl_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:49.186325+00:00
-- url     : https://prove2.me/submissions/379a8760-27f7-4a6b-a4be-47ee09cd0a4f

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_a5.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBAtOfRho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {R : Type} [CommRing R] {n' k : ℕ} (TT : Finset (Fin n')) (c : ℕ)
    {M N : Submodule R (MvPolynomial (Fin n' × Fin k) R)} (h : M ≤ N) : OpCl TT c M ≤ OpCl TT c N := by
  unfold OpCl
  apply Submodule.span_mono
  rintro y ⟨f, hf, l, h1, h2, rfl⟩
  exact ⟨f, h hf, l, h1, h2, rfl⟩
end Formalism.MainNotions.TestSideCounting
