-- Prove2me | solution 1 for UpperTheory.V.U3.eq_of_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:54.188742+00:00
-- url     : https://prove2.me/submissions/48fdb909-60bf-4a60-b979-89beafd597ae

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Theorems.hex_96.hex_f9.Thm_P2M_UpperTheory_V_U3_mat_eq_emb__1efd3f521f42
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.U3
open Matrix IsLocalRing UpperTheory.V.Alg
namespace UpperTheory.V.U3
theorem _root_.solution {m : ℕ} {R : Type*} [CommRing R] {x y : GG m R} (h : x.right = y.right) (e : emb x = emb y) :
    x = y := by
  refine SemidirectProduct.ext (Units.ext ?_) h
  ext a b
  exact (mat_eq_emb' x a b).trans (e ▸ (mat_eq_emb' y a b).symm)
end UpperTheory.V.U3
