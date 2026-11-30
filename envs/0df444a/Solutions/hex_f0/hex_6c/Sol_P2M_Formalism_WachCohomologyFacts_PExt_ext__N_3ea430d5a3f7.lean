-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_PExt_ext__N_3ea430d5a3f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:25.972391+00:00
-- url     : https://prove2.me/submissions/5c84cc20-2128-4232-ae71-ec15ab41322a

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_b8.hex_1d.Thm_Formalism_WachCohomologyFacts_PExt_mem_NN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply

set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]
variable {B : Base O A} {E : Amb B AA} {n : ℕ} (W : WachDatum E n V)
variable {W}
namespace Formalism.WachCohomologyFacts.PExt
theorem _root_.solution {z : ZMod n → V} (hz : ∀ j, ∃ m ∈ W.N j, z j = B.X • m) (i : ZMod n) (p : V × AA) :
    p ∈ NN W i ↔ extMap (W.γ i) E.γ (z i) p ∈ NN W i := by
  obtain ⟨v, a⟩ := p
  obtain ⟨m, hm, hzm⟩ := hz i
  have key : ∀ a0 : A, (algebraMap A AA a0) • z i ∈ W.N i := fun a0 => by
    rw [algebraMap_smul, hzm]; exact (W.N i).smul_mem _ ((W.N i).smul_mem _ hm)
  simp only [mem_NN, extMap_apply]
  constructor
  · rintro ⟨hv, a0, rfl⟩
    refine ⟨?_, B.γ a0, (E.γ_ext a0).symm⟩
    rw [E.γ_ext]; exact (W.N i).add_mem ((W.γ_N i v).1 hv) (key _)
  · rintro ⟨hv, b, hb⟩
    obtain ⟨a0, rfl⟩ := B.γ_bij.2 b
    have ha : a = algebraMap A AA a0 := E.γ_bij.1 (by rw [E.γ_ext, hb])
    subst ha
    refine ⟨?_, a0, rfl⟩
    rw [E.γ_ext] at hv
    have := (W.N i).sub_mem hv (key (B.γ a0))
    rw [add_sub_cancel_right] at this
    exact (W.γ_N i v).2 this
end Formalism.WachCohomologyFacts.PExt
