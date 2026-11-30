-- Prove2me | solution 1 for Formalism.L2.finrank_eq_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:46:11.71622+00:00
-- url     : https://prove2.me/submissions/041eeca3-6533-429a-b8f1-ad4cdcd1091c

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm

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
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {K₁ K₂ M₁ M₂ : Type} [Field K₁] [Field K₂] [AddCommGroup M₁] [Module K₁ M₁]
    [AddCommGroup M₂] [Module K₂ M₂] (σ : K₁ ≃+* K₂) (f : M₁ →ₛₗ[σ.toRingHom] M₂) (P : Submodule K₂ M₂)
    (hinj : Function.Injective f) (hrange : ∀ y, y ∈ P ↔ ∃ z, f z = y) :
    finrank K₁ M₁ = finrank K₂ P := by
  let g : M₁ →+ P :=
    { toFun := fun z => ⟨f z, (hrange _).2 ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a b) }
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun y => ?_⟩
    obtain ⟨z, hz⟩ := (hrange y).1 y.2
    exact ⟨z, Subtype.ext hz⟩
  have h := rank_eq_of_equiv_equiv σ (AddEquiv.ofBijective g hg) σ.bijective fun r m =>
    Subtype.ext (f.map_smulₛₗ r m)
  unfold finrank
  rw [h]
end Formalism.L2
