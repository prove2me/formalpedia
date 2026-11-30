-- Prove2me | solution 1 for GlobalTheory.PowerScalarMembership.pow_smul_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:58.656571+00:00
-- url     : https://prove2.me/submissions/05b87b03-7613-42cf-8c3a-e86ccbbb8f37

import Mathlib
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerScalarMembership
namespace GlobalTheory.PowerScalarMembership
theorem _root_.solution {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]
    (L : Submodule O V) (c : O) {x : V} {m n : ℕ} (hmn : m ≤ n) (h : c ^ m • x ∈ L) :
    c ^ n • x ∈ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mul_comm, mul_smul]
  exact L.smul_mem _ h
end GlobalTheory.PowerScalarMembership
