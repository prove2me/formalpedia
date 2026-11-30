-- Prove2me | solution 1 for GlobalTheory.CuspRep.commute_cap_lieS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:40.143878+00:00
-- url     : https://prove2.me/submissions/a1eb239b-a26f-472e-8fb9-45f1e4933d4f

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Theorems.hex_33.hex_9e.Thm_GlobalTheory_CuspRep_commute_cap_Eop
import Theorems.hex_4e.hex_b7.Thm_GlobalTheory_CuspRep_lieS_atEmb_one
import Theorems.hex_35.hex_0b.Thm_GlobalTheory_CuspRep_lieS_atEmb_I
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_CuspRep_atEmb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) (i j : Fin a) (x : Cinf E) : Commute (cap τ u) (lieS E a i j x) := by
  classical
  have hx : x = ∑ w : InfinitePlace E, atEmb w.embedding (x w) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold atEmb
    rw [InfinitePlace.mk_embedding, if_pos rfl]
  rw [hx, map_sum]
  refine Commute.sum_right _ _ _ fun w _ => ?_
  rw [atEmb_eq, map_add, map_smul, map_smul, lieS_atEmb_one, lieS_atEmb_I]
  exact (((commute_cap_Eop τ _ u i j).add_right (commute_cap_Eop τ _ u i j)).smul_right _).add_right
    ((((commute_cap_Eop τ _ u i j).sub_right (commute_cap_Eop τ _ u i j)).smul_right _).smul_right _)
end GlobalTheory.CuspRep
