-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.deltaPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:23:26.480927+00:00
-- url     : https://prove2.me/submissions/b78fd5d3-264b-42bb-8530-da42ff6d70ff

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatDeltaPt := by
  intro O Tc M _ _ _ _ _ t rr a h m
  have key : ∀ s : Finset ℕ, (∀ i ∈ s, 0 < t ∧ i < t) → ∀ m : M,
      (∏ i ∈ s, (rr 0 - rr i)) • m = (∏ i ∈ s, (a 0 - a i)) • m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ m; simp
    | insert i s hi ih =>
      intro hs m
      obtain ⟨h0, hit⟩ := hs i (Finset.mem_insert_self i s)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_smul, mul_smul,
        ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) m, sub_smul, sub_smul, h 0 h0, h i hit]
  exact key _ (fun i hi => by rw [Finset.mem_Ioo] at hi; omega) m
end Formalism.RepresentationBoundsCohomology.BR
