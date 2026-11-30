-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_PExt_ext_N__a920ac7045e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:24.373243+00:00
-- url     : https://prove2.me/submissions/6e5f3f28-a50a-43d3-b917-2437d92c7f8e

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
theorem _root_.solution {y : ZMod n → V} {k0 : ℕ} (hk0 : ∀ j, B.q ^ k0 • y j ∈ W.N j) (i : ZMod n) :
    ∀ p ∈ NN W (i + 1), ∃ k : ℕ, B.q ^ k • p ∈
      Submodule.span A (extMap (W.φ i) E.φ (y (i + 1)) '' (NN W i : Set (V × AA))) := by
  rintro ⟨v, a⟩ hp
  obtain ⟨hv, a0, rfl⟩ := (mem_NN W _ _).1 hp
  set S := Submodule.span A (extMap (W.φ i) E.φ (y (i + 1)) '' (NN W i : Set (V × AA)))
  have hw : B.q ^ k0 • (v - a0 • y (i + 1)) ∈ W.N (i + 1) := by
    rw [smul_sub, smul_comm]
    exact sub_mem ((W.N _).smul_mem _ hv) ((W.N _).smul_mem _ (hk0 _))
  obtain ⟨k2, hk2⟩ := W.N_φ i _ hw
  have hsub : (fun w => ((w, (0 : AA)) : V × AA)) '' (W.φ i '' (W.N i : Set V)) ⊆
      extMap (W.φ i) E.φ (y (i + 1)) '' (NN W i : Set (V × AA)) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(w, 0), (mem_NN W i _).2 ⟨hw, 0, map_zero _⟩, by simp⟩
  have h1 : ((B.q ^ k2 • B.q ^ k0 • (v - a0 • y (i + 1)), (0 : AA)) : V × AA) ∈ S := by
    have e : (fun w => ((w, (0 : AA)) : V × AA)) '' (W.φ i '' (W.N i : Set V)) =
        (LinearMap.inl A V AA) '' (W.φ i '' (W.N i : Set V)) := rfl
    have : ((B.q ^ k2 • B.q ^ k0 • (v - a0 • y (i + 1)), (0 : AA)) : V × AA) ∈
        Submodule.span A ((fun w => ((w, (0 : AA)) : V × AA)) '' (W.φ i '' (W.N i : Set V))) := by
      rw [e, Submodule.span_image]
      exact ⟨_, hk2, rfl⟩
    exact Submodule.span_mono hsub this
  have h2 : ((y (i + 1), 1) : V × AA) ∈ S :=
    Submodule.subset_span ⟨(0, 1), (mem_NN W i _).2 ⟨zero_mem _, 1, map_one _⟩, by simp⟩
  refine ⟨k2 + k0, ?_⟩
  have := add_mem h1 (S.smul_mem (B.q ^ (k2 + k0) * a0) h2)
  convert this using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_mk]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, ← pow_add]
    abel
  · simp [Algebra.smul_def]
end Formalism.WachCohomologyFacts.PExt
