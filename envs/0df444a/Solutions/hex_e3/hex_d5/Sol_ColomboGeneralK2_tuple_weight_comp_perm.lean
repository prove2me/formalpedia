-- Prove2me | solution 1 for ColomboGeneralK2.tuple_weight_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:51.190267+00:00
-- url     : https://prove2.me/submissions/b414c8e3-e9fe-42ce-9d0d-2b88e4bfa297

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat} (w : Fin s → R)
    (x : Fin m → Fin s) (σ : Equiv.Perm (Fin m)) :
    (∏ q, w (x (σ q))) = ∏ q, w (x q) := by
  exact Fintype.prod_equiv σ (fun q ↦ w (x (σ q)))
    (fun q ↦ w (x q)) (fun _ ↦ rfl)
end ColomboGeneralK2
