-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:52.704343+00:00
-- url     : https://prove2.me/submissions/b2989981-7603-4c82-9ba4-298668e2be48

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Theorems.hex_38.hex_de.Thm_LateralTheory_E_E4_CurveCut_finite_of_mv
import Theorems.hex_44.hex_c3.Thm_LateralTheory_E_E4_CurveCut_subsingleton_of_mv
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut
theorem _root_.solution (hH0 : H0TwistOverClosedField) (hMV : LeafMV) (hCov : LeafCover) : LeafCurve := by
  intro hH q _ Ω _ _ hq i hB C c hc
  have hC2 : C2 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨U, V, hUV, hW⟩ := hCov Ω c hc

  have key : ∀ W ∈ ({U, V, U ⊓ V} : Set C.Opens), ∀ m : ℤ,
      (m = 0 ∨ m = 1 → Finite (Ht q (sch.obj W.toScheme) m i)) ∧ (2 ≤ m → Subsingleton (Ht q (sch.obj W.toScheme) m i)) := by
    intro W hWm m
    obtain ⟨B, _, _, _, _, ⟨e⟩⟩ := hW W hWm
    have eq := isoH (ZMod q) (tw q i) e m
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases hm with rfl | rfl
      · have h0 := hH0 hH q Ω hq i
        have := h0.1
        have hbij := h0.2 (Spec.map (CommRingCat.ofHom (algebraMap Ω B)) : Sp B ⟶ Sp Ω)
        have : Finite (Ht q (sch.obj (Sp B)) 0 i) := Finite.of_surjective _ hbij.2
        exact Finite.of_equiv _ eq
      · have := hB B
        exact Finite.of_equiv _ eq
    · have := hC2 q Ω B hq m i hm
      exact eq.symm.injective.subsingleton
  have hU : U ∈ ({U, V, U ⊓ V} : Set C.Opens) := by simp
  have hV : V ∈ ({U, V, U ⊓ V} : Set C.Opens) := by simp
  have hI : U ⊓ V ∈ ({U, V, U ⊓ V} : Set C.Opens) := by simp
  refine ⟨?_, ?_, ?_⟩
  · have := finite_of_mv hMV hH (ZMod q) (tw q i) C U V hUV 0 ((key _ hI 0).1 (Or.inl rfl))
      ((key _ hU 1).1 (Or.inr rfl)) ((key _ hV 1).1 (Or.inr rfl))
    simpa using this
  · have := finite_of_mv hMV hH (ZMod q) (tw q i) C U V hUV 1 ((key _ hI 1).1 (Or.inr rfl))
      (by have := (key _ hU (1 + 1)).2 (by norm_num); exact Finite.of_subsingleton)
      (by have := (key _ hV (1 + 1)).2 (by norm_num); exact Finite.of_subsingleton)
    exact this
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = k + 1 := ⟨m - 1, by ring⟩
    exact subsingleton_of_mv hMV hH (ZMod q) (tw q i) C U V hUV k ((key _ hI k).2 (by omega))
      ((key _ hU (k + 1)).2 (by omega)) ((key _ hV (k + 1)).2 (by omega))
end LateralTheory.E.E4.CurveCut
