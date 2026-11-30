-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:52:02.850128+00:00
-- url     : https://prove2.me/submissions/0ac029a6-3cd6-46d4-9e01-6d2b912aa63d

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Theorems.hex_43.hex_6a.Thm_P2M_Formalism_RepresentationBoundsCohomology_JW_one_add_pow_sub_one__51a7141605d7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution : StatXi := by
  intro O A _ _ _ S ι As _ jS πs hπ
  have hx : ∀ i, jS (xOf S.ℓ S.s πs) i = S.X := by
    intro i
    change ((Pi.evalRingHom (fun _ => A) i).comp jS) (xOf S.ℓ S.s πs) = S.X
    rw [S.X_eq, xOf, map_sub, map_pow, map_add, map_one]
    simp [hπ, HidaSetting.ε]
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro i
    have h1 : jS (xiOf S.ℓ S.s πs) i
        = ∑ k ∈ Finset.range S.ℓ, ((S.ℓ.choose (k + 1) : ℕ) : A) * (jS (xOf S.ℓ S.s πs) i) ^ k := by
      change ((Pi.evalRingHom (fun _ => A) i).comp jS) (xiOf S.ℓ S.s πs) = _
      simp only [xiOf, map_sum, map_mul, map_natCast, map_pow]
      rfl
    rw [h1, hx]
    rfl
  · obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (1 + πs) 1 (S.ℓ ^ (S.s - 1))
    refine ⟨t, ?_⟩
    rw [xOf]
    simpa using ht
  · exact one_add_pow_sub_one' _ _
end Formalism.RepresentationBoundsCohomology.JW
