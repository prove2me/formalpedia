-- Prove2me | solution 1 for GlobalTheory.ConjSeq.ConjSub.exists_sub_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T11:48:44.503105+00:00
-- url     : https://prove2.me/submissions/67ff3a7b-99ba-4261-9266-9aaa4c573378

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_13.hex_95.Thm_GlobalTheory_AmpleSpread_exists_basicOpen_le
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
open GlobalTheory GlobalTheory.ConjSeq GlobalTheory.ConjSeq.ConjSub
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul)
namespace GlobalTheory.ConjSeq.ConjSub
theorem _root_.solution {X : Scheme.{0}} {F : X.Modules}
    (N : ∀ V : X.Opens, IsAffineOpen V → Submodule Γ(X, V) Γ(F, V))
    (hres : ∀ (V W : X.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) (s : Γ(F, V)),
      s ∈ N V hV → resM F h s ∈ N W hW)
    (hloc : ∀ (V : X.Opens) (hV : IsAffineOpen V) (f : Γ(X, V)) (s : Γ(F, V)),
      resM F (X.basicOpen_le f) s ∈ N _ (hV.basicOpen f) → ∃ n : ℕ, f ^ n • s ∈ N V hV) :
    ∃ C : GlobalTheory.VB.Sub F, ∀ (V : X.Opens) (hV : IsAffineOpen V) (s : Γ(F, V)),
      s ∈ C.sec V ↔ s ∈ N V hV := by
  let S : ∀ U : X.Opens, Submodule Γ(X, U) Γ(F, U) := fun U =>
    { carrier := {s | ∀ (V : X.Opens) (hV : IsAffineOpen V) (h : V ≤ U), resM F h s ∈ N V hV}
      add_mem' := fun hs ht V hV h => by rw [map_add]; exact add_mem (hs V hV h) (ht V hV h)
      zero_mem' := fun V hV h => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun a s hs V hV h => by
        rw [resM_smul]; exact Submodule.smul_mem _ _ (hs V hV h) }
  have hS : ∀ (U : X.Opens) (s : Γ(F, U)), s ∈ S U ↔
      ∀ (V : X.Opens) (hV : IsAffineOpen V) (h : V ≤ U), resM F h s ∈ N V hV := fun _ _ => Iff.rfl
  refine ⟨⟨S, fun {U W} h s hs => (hS _ _).2 fun V hV h' => ?_, fun {U s} H =>
    (hS _ _).2 fun V hV h => ?_⟩, fun V hV s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [resM_resM]
    exact (hS _ _).1 hs V hV _
  · let G : Set Γ(X, V) := {f | ∃ n : ℕ, f ^ n • resM F h s ∈ N V hV}
    have hG : Ideal.span G = ⊤ := by
      rw [← hV.self_le_iSup_basicOpen_iff]
      intro x hx
      obtain ⟨W, hW, hxW, hs⟩ := H x (h hx)
      obtain ⟨f, hf, hxf⟩ := hV.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
      refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f, hloc V hV f _ ?_⟩, hxf⟩
      have := (hS _ _).1 hs _ (hV.basicOpen f) hf
      rwa [resM_resM, ← resM_resM h (X.basicOpen_le f)] at this
    exact Submodule.mem_of_span_eq_top_of_smul_pow_mem _ G hG _ fun r => r.2
  · have := (hS _ _).1 hs V hV le_rfl
    rwa [resM_self] at this
  · exact (hS _ _).2 fun W hW h => hres V W hV hW h s hs
end GlobalTheory.ConjSeq.ConjSub
