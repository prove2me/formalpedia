-- Prove2me | solution 1 for GlobalTheory.PrimLift.exists_primitive_of_simplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:13.581575+00:00
-- url     : https://prove2.me/submissions/7468ad67-8d1d-40a6-b352-6b4d4312aa2f

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMapStatement
import Definitions.hex_2d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitiveStatement
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneForm
import Theorems.hex_0c.hex_05.Thm_GlobalTheory_PrimLift_isOpen_eq_of_hasFDerivAt
import Theorems.hex_17.hex_41.Thm_GlobalTheory_PrimLift_exists_ball_primitive
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
import Theorems.hex_25.hex_90.Thm_GlobalTheory_T_etale_lift_global_primitive
import Theorems.hex_23.hex_0f.Thm_GlobalTheory_T_etale_space_covering_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
open Metric Set Topology
namespace GlobalTheory.PrimLift
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set V} (w₁ : V → V →L[ℝ] ℂ), IsOpen U → SimplyConnectedSpace U → ContDiffOn ℝ 1 w₁ U → (∀ a ∈ U, ∀ x y : V, fderiv ℝ w₁ a x y = fderiv ℝ w₁ a y x) → ∃ F : V → ℂ, ∀ a ∈ U, HasFDerivAt F (w₁ a) a := by
  intro V _ _ _ U w hU hsc hw hsymm
  classical

  let P : Set U → (U → ℂ) → Prop := fun O f => IsOpen O ∧
    ∃ g : V → ℂ, (∀ y ∈ O, f y = g y) ∧ ∀ y ∈ O, HasFDerivAt g (w y) y
  have hopenmap : IsOpenMap (Subtype.val : U → V) := hU.isOpenMap_subtype_val
  have h1 : ∀ O f, P O f → IsOpen O := fun O f h => h.1
  have h2 : ∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f := by
    rintro O O' f ⟨-, g, hfg, hg⟩ hO' hsub
    exact ⟨hO', g, fun y hy => hfg y (hsub hy), fun y hy => hg y (hsub hy)⟩
  have h3 : ∀ O f (c : ℂ), P O f → P O (fun y => f y + c) := by
    rintro O f c ⟨hO, g, hfg, hg⟩
    exact ⟨hO, fun v => g v + c, fun y hy => by simp [hfg y hy], fun y hy => (hg y hy).add_const c⟩
  have h4 : ∀ x, ∃ O f, x ∈ O ∧ P O f := by
    intro x
    obtain ⟨r, hr, -, g, hg⟩ := exists_ball_primitive w hU hw hsymm x x.2
    refine ⟨Subtype.val ⁻¹' ball (x : V) r, fun y => g y, mem_ball_self hr,
      isOpen_ball.preimage continuous_subtype_val, g, fun _ _ => rfl, fun y hy => hg y hy⟩
  have h5 : ∀ O f g, P O f → P O g → IsOpen {y | y ∈ O ∧ f y = g y} := by
    rintro O f g ⟨hO, gf, hfgf, hgf⟩ ⟨-, gg, hggg, hgg⟩
    have hO' : IsOpen (Subtype.val '' O) := hopenmap O hO
    have ho := isOpen_eq_of_hasFDerivAt w hO'
      (fun y hy => by obtain ⟨y, hy, rfl⟩ := hy; exact hgf y hy)
      (fun y hy => by obtain ⟨y, hy, rfl⟩ := hy; exact hgg y hy)
    convert ho.preimage continuous_subtype_val using 1
    ext y
    simp only [mem_setOf_eq, mem_preimage]
    constructor
    · rintro ⟨hy, he⟩; exact ⟨⟨y, hy, rfl⟩, by rw [← hfgf y hy, ← hggg y hy, he]⟩
    · rintro ⟨⟨z, hz, hzy⟩, he⟩
      have : z = y := Subtype.ext hzy
      subst this
      exact ⟨hz, by rw [hfgf z hz, hggg z hz, he]⟩
  have hcov : IsCoveringMap (Etale.proj P) := (GlobalTheory.T.etale_space_covering_map) P h1 h2 h3 h4 h5
  haveI : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := (GlobalTheory.T.etale_lift_global_primitive) P h1 h2 h3 h4 hcov
  refine ⟨fun v => if h : v ∈ U then F ⟨v, h⟩ else 0, fun a ha => ?_⟩
  obtain ⟨O, f, haO, ⟨hO, g, hfg, hg⟩, hFf⟩ := hF ⟨a, ha⟩
  have hO' : IsOpen (Subtype.val '' O) := hopenmap O hO
  refine (hg ⟨a, ha⟩ haO).congr_of_eventuallyEq ?_
  filter_upwards [hO'.mem_nhds ⟨⟨a, ha⟩, haO, rfl⟩] with v hv
  obtain ⟨y, hy, rfl⟩ := hv
  simp only [Subtype.coe_prop, dif_pos]
  rw [hFf hy, hfg y hy]
end GlobalTheory.PrimLift
