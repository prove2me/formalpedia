-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:24:33.27032+00:00
-- url     : https://prove2.me/submissions/a51838e8-0074-4d63-97bb-9b43103a707a

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_4b.hex_ce.Thm_Formalism_MainNotions_G_LatticeSystems_jl_prod_self
import Theorems.hex_53.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_jl_emb_smul
import Theorems.hex_0c.hex_c7.Thm_Formalism_MainNotions_G_LatticeSystems_jl_good
import Theorems.hex_cb.hex_ed.Thm_Formalism_MainNotions_G_LatticeSystems_jl_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
open Pointwise
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (Dd cStar : ℕ)
    (κ : Fin G.P.nV → ℝ) (_hB : B.Nonempty) (hc : 4 * (Dd + 1) ≤ cStar) (hD : JDelta G)
    (hS1 : JStep1 G t B (Dd + 1)) (hSm : ∀ v ∈ B, JSmith G v (t v) Dd cStar (κ v))
    (hBase : ∀ v, JBase G v) : JLocal G t B Dd κ := by
  classical
  intro i L hL
  have key : ∀ v, ∃ (β : Fin (dimV G.Kf (G.P.lam0 v)) → Pol G v)
      (bad : Finset (Fin (dimV G.Kf (G.P.lam0 v)))),
      piLattice₂ G v (t v) (vertexLabel B v) (L v) = Submodule.span G.O (Set.range β) ∧
      (v ∈ B → (bad.card : ℝ) ≤ κ v * (dimV G.Kf (G.P.lam0 v) : ℝ) ∧
        ∀ a, a ∉ bad → ∀ f : ∀ u, Pol G u,
          (∀ u, u ≠ v → f u ∈ piLattice₂ G u (t u) (vertexLabel B u) (L u)) →
          delta G i L (G.P.vEmb v ((p : G.O) ^ Dd • β a) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u)) ∈
            JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B)) := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨K, src, F, b, bad, e1, e2, e3, e4, e5, e6⟩ := hSm v hv (L v) (hL v)
      refine ⟨b, bad, ?_, fun _ => ⟨e5, fun a ha f hf =>
        jl_good G t B Dd cStar hc hD hS1 v hv i L hL K src F e1 e2 e3 f hf _ (e6 a ha)⟩⟩
      have hs : vertexLabel B v = Slot.dual := by simp [vertexLabel, hv]
      rw [hs]
      exact e4
    · obtain ⟨b, hb⟩ := hBase v (t v) (L v) (hL v)
      refine ⟨b, ∅, ?_, fun h => absurd h hv⟩
      have hs : vertexLabel B v = Slot.base := by simp [vertexLabel, hv]
      rw [hs]
      exact hb
  choose β bad hβ hbad using key
  have hmemβ : ∀ (a : ∀ v, Fin (dimV G.Kf (G.P.lam0 v))) (u : Fin G.P.nV),
      β u (a u) ∈ piLattice₂ G u (t u) (vertexLabel B u) (L u) := by
    intro a u
    rw [hβ u]
    exact Submodule.subset_span ⟨a u, rfl⟩
  let idx : Finset (∀ v, Fin (dimV G.Kf (G.P.lam0 v))) :=
    Fintype.piFinset fun v => if v ∈ B then bad v else Finset.univ
  let prodOf : (∀ v, Fin (dimV G.Kf (G.P.lam0 v))) → G.P.Xsp := fun a => ∏ v, G.P.vEmb v (β v (a v))
  refine ⟨idx.image prodOf, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
    have h0 : prodOf a ∈ G.P.tenV (fun v => piLattice₂ G v (t v) (vertexLabel B v) (L v)) :=
      Submodule.subset_span ⟨fun v => β v (a v), fun v => hmemβ a v, rfl⟩
    exact h0
  · calc ((idx.image prodOf).card : ℝ) ≤ (idx.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = ∏ v, (((if v ∈ B then bad v else Finset.univ).card : ℕ) : ℝ) := by
          rw [Fintype.card_piFinset]
          push_cast
          rfl
      _ ≤ ∏ v, ((if v ∈ B then κ v else 1) * (dimV G.Kf (G.P.lam0 v) : ℝ)) := by
          refine Finset.prod_le_prod (fun v _ => Nat.cast_nonneg _) (fun v _ => ?_)
          by_cases hv : v ∈ B
          · simp only [hv, if_true]
            exact (hbad v hv).1
          · simp [hv]
      _ = (∏ v ∈ B, κ v) * ((∏ v, dimV G.Kf (G.P.lam0 v) : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
          push_cast
          rfl
  · have hle : G.P.tenV (fun v => Submodule.span G.O (Set.range (β v))) ≤
        jl_Q G hD i L ((p : G.O) ^ Dd) (JBof G t B ⊔ sc G ((p : G.O) ^ (Dd + 1)) (MBof G t B))
          (Submodule.span G.O (↑(idx.image prodOf) : Set G.P.Xsp)) := by
      refine jl_span G _ β _ (fun a => ?_)
      by_cases hall : ∀ v ∈ B, a v ∈ bad v
      · have ha : a ∈ idx := by
          rw [Fintype.mem_piFinset]
          intro v
          by_cases hv : v ∈ B
          · simp only [hv, if_true]
            exact hall v hv
          · simp [hv]
        refine ⟨0, (p : G.O) ^ Dd • prodOf a, by simp [prodOf], ?_, ?_⟩
        · rw [jl_delta_zero G hD]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Finset.mem_coe.2 (Finset.mem_image_of_mem prodOf ha)))
      · push Not at hall
        obtain ⟨v, hv, hav⟩ := hall
        refine ⟨(p : G.O) ^ Dd • prodOf a, 0, by simp [prodOf], ?_, Submodule.zero_mem _⟩
        have e : (p : G.O) ^ Dd • prodOf a =
            G.P.vEmb v ((p : G.O) ^ Dd • β v (a v)) *
              ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (β u (a u)) := by
          rw [jl_emb_smul, smul_mul_assoc]
          congr 1
          exact jl_prod_self G v (fun u => β u (a u))
        rw [e]
        exact (hbad v hv).2 (a v) hav (fun u => β u (a u)) (fun u _ => hmemβ a u)
    have heq : (fun v => piLattice₂ G v (t v) (vertexLabel B v) (L v)) =
        fun v => Submodule.span G.O (Set.range (β v)) := funext hβ
    intro ξ hξ
    have hξ' : ξ ∈ G.P.tenV (fun v => piLattice₂ G v (t v) (vertexLabel B v) (L v)) := hξ
    rw [heq] at hξ'
    exact hle hξ'
end Formalism.MainNotions.G.LatticeSystems
