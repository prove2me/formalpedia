-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_PExt_ext__sub_9968e99502b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:28.433299+00:00
-- url     : https://prove2.me/submissions/338d91cc-a315-4692-9e02-2a099a4f602d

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
theorem _root_.solution {z : ZMod n → V} (hz : ∀ j, ∃ m ∈ W.N j, z j = B.X • m) (i : ZMod n) :
    ∀ p ∈ NN W i, ∃ p' ∈ NN W i, extMap (W.γ i) E.γ (z i) p - p = B.X • p' := by
  rintro ⟨v, a⟩ hp
  obtain ⟨hv, a0, rfl⟩ := (mem_NN W i _).1 hp
  obtain ⟨m, hm, hzm⟩ := hz i
  obtain ⟨x', hx', hx⟩ := W.γ_sub i v hv
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (B.γ_modX a0)
  refine ⟨(x' + B.γ a0 • m, algebraMap A AA d),
    (mem_NN W i _).2 ⟨(W.N i).add_mem hx' ((W.N i).smul_mem _ hm), d, rfl⟩, ?_⟩
  simp only [extMap_apply, E.γ_ext, Prod.mk_sub_mk, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · simp only
    rw [add_sub_right_comm, hx, hzm, algebraMap_smul, smul_add, smul_smul, smul_smul, mul_comm]
  · simp only
    rw [← map_sub, ← hd, Algebra.smul_def, ← map_mul, mul_comm]
end Formalism.WachCohomologyFacts.PExt
