-- Prove2me | solution 1 for GlobalTheory.commensurable_map_conj_prod_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:13:33.755714+00:00
-- url     : https://prove2.me/submissions/dd0310d7-9397-458d-bfe1-5134db7a2c63

import Mathlib
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPi
import Theorems.hex_5c.hex_7d.Thm_GlobalTheory_relIndex_prod_pi_ne_zero
import Theorems.hex_cc.hex_e0.Thm_GlobalTheory_map_conj_prod_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {A : Type} [Group A] {m : ℕ} {B : Fin m → Type} [∀ i, Group (B i)] (H : Subgroup A) (K : ∀ i, Subgroup (B i)) (g : A × ((i : Fin m) → B i)), Subgroup.Commensurable (H.map (MulAut.conj g.1).toMonoidHom) H → (∀ i, Subgroup.Commensurable ((K i).map (MulAut.conj (g.2 i)).toMonoidHom) (K i)) → Subgroup.Commensurable ((H.prod (Subgroup.pi Set.univ K)).map (MulAut.conj g).toMonoidHom) (H.prod (Subgroup.pi Set.univ K)) := by
  intro A _ m B _ H K g hH hK
  rw [map_conj_prod_pi]
  exact ⟨relIndex_prod_pi_ne_zero _ _ _ _ hH.1 fun i => (hK i).1,
    relIndex_prod_pi_ne_zero _ _ _ _ hH.2 fun i => (hK i).2⟩
end GlobalTheory
