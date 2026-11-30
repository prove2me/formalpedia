-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Yzb2_aux1__aef71f61c67f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:40.737312+00:00
-- url     : https://prove2.me/submissions/8ab99c23-3b7d-43a2-be1a-5b61273273f7

import Mathlib
import Definitions.hex_b0.hex_b6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LidxFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Yzb2.aux1
theorem _root_.solution.{u_1, u_2} :
    ∀ {R : Type u_2} [inst : CommRing R] {W : Type u_1} [inst_1 : AddCommGroup W] [inst_2 : _root_.Module R W]
      (S : Submonoid R) (L : Submodule R W) {x y : W},
      x ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} → x + y ∈ {x : W | ∃ s ∈ S, s • x ∈ L} := by
  rintro R _ W _ _ S L x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
  refine ⟨s * t, S.mul_mem hs ht, ?_⟩
  have e : (s * t) • (x + y) = t • (s • x) + s • (t • y) := by
    simp only [smul_add, smul_smul, mul_comm]
  rw [e]
  exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)
end UpperTheory.Reformulated.B.Yzb2.aux1
