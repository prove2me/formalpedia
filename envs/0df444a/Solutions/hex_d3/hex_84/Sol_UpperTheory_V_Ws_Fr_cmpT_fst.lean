-- Prove2me | solution 1 for UpperTheory.V.Ws.Fr.cmpT_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:37:16.042766+00:00
-- url     : https://prove2.me/submissions/8dfb7c5b-6c7c-449d-a607-08c02b853e0a

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_da.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FGe
import Definitions.hex_40.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
open UpperTheory.V.Ws.Fr
variable {O Γ : Type} [CommRing O] [Group Γ] (Φ : Fr O Γ) {R : Type} [CommRing R]
namespace UpperTheory.V.Ws.Fr
theorem _root_.solution (m : Fin 4 → ℤ) (p : ℤ) (x : (Γ → M4 R) × (Φ.ι → M4 R)) (g : Γ) :
    (Φ.cmpT m p x).1 g = cmp m p (x.1 g) := rfl
end UpperTheory.V.Ws.Fr
