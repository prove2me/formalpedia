-- Prove2me | solution 1 for Formalism.L2.G.Pend.sum_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:37:50.807025+00:00
-- url     : https://prove2.me/submissions/3634ca17-1ca0-4446-a29c-4f92d93bd78a

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_24.hex_67.Thm_Formalism_L2_G_Pend_orbit_sum_stabilizer
import Theorems.hex_09.hex_71.Thm_Formalism_L2_G_Pend_sum_orb
import Theorems.hex_df.hex_1f.Thm_Formalism_L2_G_Pend_mem_TT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))
include h1 hm
namespace Formalism.L2.G.Pend
theorem _root_.solution (S : A → Prop) (Rp : Finset A) (hRp : ∀ a ∈ Rp, S a)
    (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0)
    (hst : ∀ a, S a → 0 < Nat.card {γ : Γ // sm γ a = a}) (B : Finset A) (hB : ∀ b ∈ B, S b) (f : A → K) :
    ∑ b ∈ B, f b = ∑ b0 ∈ Rp.attach, (Nat.card {γ : Γ // sm γ b0.1 = b0.1} : K)⁻¹ *
      ∑ γ ∈ TT sm h1 hm b0.1 (Nat.card_pos_iff.1 (hst b0.1 (hRp b0.1 b0.2))).2 B, f (sm γ b0.1) := by
  rw [sum_orb sm S Rp hex B hB f, ← Finset.sum_attach]
  refine Finset.sum_congr rfl (fun b0 _ => ?_)
  rw [orbit_sum_stabilizer sm h1 hm b0.1 B f _ (mem_TT sm h1 hm b0.1 _ B), ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.2 (hst b0.1 (hRp b0.1 b0.2)).ne'
end Formalism.L2.G.Pend
