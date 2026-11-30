-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.relation_lemma_of_large_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:45.179683+00:00
-- url     : https://prove2.me/submissions/8d989654-984c-4da8-ae1d-ad3d59ae2193

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_35.hex_f8.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_relation_length_abstract
import Theorems.hex_32.hex_28.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kapN_act
import Theorems.hex_24.hex_28.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kapU_inj
import Theorems.hex_9d.hex_d6.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_mem_homRho
import Theorems.hex_2d.hex_42.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_mem_homChi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_24.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_exists_bump
import Theorems.hex_a2.hex_ed.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_length_ccAt
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (hG : GoodCongruenceObjects N r ρ π S) (g : ℕ)
    (hcard : ((g * R.nV : ℕ) : Cardinal) < Cardinal.mk (kk N i))
    (Rel : Set (Fin g → S.X' → MatN N i))
    (hRel : ∀ θ ∈ Rel, ∀ j, InR' N r S (θ j)) (h0 : 0 ∈ Rel)
    (hadd : ∀ θ ∈ Rel, ∀ θ' ∈ Rel, θ + θ' ∈ Rel)
    (hmul : ∀ a, InR' N r S a → ∀ θ ∈ Rel, (fun j => a * θ j) ∈ Rel)
    (hne : ∀ x', S.p x' ∉ N.Z i → ∃ v : Fin g → Fin R.nV → KK N i, v ≠ 0 ∧
      ∀ θ ∈ Rel, ∑ j, ((θ j x').map (toK N i)).mulVec (v j) = 0)
    (hfρ : Module.length (N.O i) ↥(homRho N S Rel) < ⊤)
    (hfχ : ∀ c, Module.length (N.O i) ↥(homChi N S Rel c) < ⊤) :
    N.vcc i π ≤ lenUnit (O := N.O i) (N.l i) ↥(homRho N S Rel) +
      ∑ c, lenUnit (O := N.O i) (N.l i) ↥(homChi N S Rel c) := by
  classical
  obtain ⟨-, -, hint, hsurj, -, -, -, ⟨-, -, -, ⟨b, -, hfree⟩, -⟩, -, ⟨hπ', -⟩, -, hL51⟩ := hG
  let RelS : Submodule (N.O i) (Fin g → algR' N r S) :=
    { carrier := {θ | (fun j => (θ j : S.X' → MatN N i)) ∈ Rel}
      zero_mem' := h0
      add_mem' := fun {θ θ'} hθ hθ' => hadd _ hθ _ hθ'
      smul_mem' := fun c θ hθ => by
        have h := hmul _ ((algR' N r S).algebraMap_mem c) _ hθ
        have he : (fun j => algebraMap (N.O i) (S.X' → MatN N i) c * (θ j : S.X' → MatN N i)) =
            fun j => (((c • θ) j : algR' N r S) : S.X' → MatN N i) := by
          funext j
          simp [Algebra.smul_def]
        rw [he] at h
        exact h }
  have hnoeth : IsNoetherian (N.O i) (algR' N r S) :=
    inferInstanceAs (IsNoetherian (N.O i) (Subalgebra.toSubmodule (algR' N r S)))
  have key := relation_length_abstract (algR' N r S) S.π' S.e (fun a => S.ψρ a.1) (fun c a => S.ψχ c a.1)
    (fun a u => hint a.1 a.2 u) (N.T i) S.T' (N.Z i : Set (N.X i)) S.p R.t.factorial b
    (fun f' hf' => by
      obtain ⟨cf, hcf, -⟩ := hfree f' hf'
      exact ⟨fun k => (cf k : N.X i → N.O i), fun k => (cf k).2, hcf⟩)
    (fun x _ a ha => by
      obtain ⟨gx, hgx, hgx0⟩ := Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.exists_bump (N.T i) (N.T_sep i) x
      have hu := (hfree 0 S.T'.zero_mem).unique (y₁ := fun k => a k • gx) (y₂ := 0)
        (by
          funext x'
          simp only [Pi.zero_apply, Finset.sum_apply, Pi.mul_apply]
          by_cases hx' : S.p x' = x
          · have h := ha x' hx'
            have h2 : ∑ k, ((a k • gx : N.T i) : N.X i → N.O i) (S.p x') * b k x' =
                (gx : N.X i → N.O i) (S.p x') * ∑ k, a k * b k x' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              show a k * (gx : N.X i → N.O i) (S.p x') * b k x' = _
              ring
            rw [h2, h, mul_zero]
          · refine (Finset.sum_eq_zero fun k _ => ?_).symm
            show a k * (gx : N.X i → N.O i) (S.p x') * b k x' = 0
            rw [hgx0 _ hx', mul_zero, zero_mul])
        (by
          funext x'
          simp [Finset.sum_apply])
      funext k
      have hk := congrArg (fun z : N.T i => (z : N.X i → N.O i) x) (congrFun hu k)
      have hk' : a k * (gx : N.X i → N.O i) x = 0 := hk
      exact (mul_eq_zero.mp hk').resolve_right hgx)
    (fun B => by
      obtain ⟨a, ha, hB⟩ := hsurj B
      exact ⟨⟨a, ha⟩, hB⟩)
    g hcard
    (fun Θ => hL51.2 g (fun p q => (Θ p q : S.X' → MatN N i)) (fun p q => (Θ p q).2))
    RelS (IsNoetherian.noetherian RelS)
    (fun a θ hθ => hmul a.1 a.2 _ hθ)
    (fun x' hx' => by
      obtain ⟨v, hv0, hv⟩ := hne x' (by simpa using hx')
      exact ⟨v, hv0, fun θ hθ => hv _ hθ⟩)
    (Qρ := KOr N i) (Qχ := KmodO (N.O i))
    (kapN N i).toLinearMap (kapN N i).injective (Formalism.MainNotions.N.matQ N) (kapN_act N)
    (homRho N S Rel)
    (fun w hw => (mem_homRho N S Rel w).mpr fun θ hθ => hw (fun j => ⟨θ j, hRel θ hθ j⟩) hθ)
    (kapU N i) (kapU_inj N)
    (homChi N S Rel)
    (fun c w hw => (mem_homChi N S Rel c w).mpr fun θ hθ => hw (fun j => ⟨θ j, hRel θ hθ j⟩) hθ)
  rw [hπ', ← Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br.length_ccAt] at key
  obtain ⟨nρ, hnρ⟩ := ENat.ne_top_iff_exists.mp hfρ.ne
  have hχ' : ∀ c, ∃ k : ℕ, (k : ℕ∞) = Module.length (N.O i) ↥(homChi N S Rel c) :=
    fun c => ENat.ne_top_iff_exists.mp (hfχ c).ne
  choose nχ hnχ using hχ'
  simp only [NData.vcc, lenUnit, ← hnρ, ← hnχ, ENat.toNat_natCast]
  have key2 : Module.length (N.O i) (N.O i ⧸ ccAt (N.T i) (N.Z i) π) ≤
      ((nρ + ∑ c, nχ c : ℕ) : ℕ∞) := by
    push_cast
    rw [hnρ]
    simp only [hnχ]
    exact key
  have key3 := ENat.toNat_le_of_le_natCast key2
  rw [← Finset.sum_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast key3
end Formalism.MainNotions.LargeLevelLemmas.Br
