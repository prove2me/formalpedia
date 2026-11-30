-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.design_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:50:41.286136+00:00
-- url     : https://prove2.me/submissions/f26382b1-f0cd-4286-8f9a-4272d80a52fb

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
import Definitions.hex_e7.hex_75.Def_Formalism_AdmissibleDesigns_DesignNormalizedOfAdmitted
import Theorems.hex_25.hex_5a.Thm_Formalism_MainNotions_N_K_Norm_blockPoly_conj
import Theorems.hex_c7.hex_02.Thm_Formalism_MainNotions_N_K_Norm_rank_conj
import Theorems.hex_ba.hex_d5.Thm_Formalism_MainNotions_N_K_Norm_phiC_ne
import Theorems.hex_26.hex_1a.Thm_Formalism_MainNotions_N_K_Norm_inR_phiC
import Theorems.hex_54.hex_c6.Thm_Formalism_MainNotions_N_K_Norm_phiC_rel
import Theorems.hex_bc.hex_96.Thm_Formalism_MainNotions_N_K_Norm_phiC_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bc.hex_3f.Thm_Formalism_MainNotions_N_Inst_psiChi_eB
import Theorems.hex_2b.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_conjK_self
import Theorems.hex_4b.hex_1f.Thm_Formalism_MainNotions_N_K_Norm_normAt_rN
import Theorems.hex_9c.hex_97.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_act_inR
import Theorems.hex_80.hex_d9.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_eq_diag_of
import Theorems.hex_8f.hex_54.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_prod_Icc_fin
import Theorems.hex_af.hex_71.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_rr_inj
import Theorems.hex_0a.hex_be.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_tSpan_of_inR
import Theorems.hex_20.hex_f9.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_transfer
import Theorems.hex_96.hex_ba.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_blockPoly_eq
import Theorems.hex_04.hex_a6.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_diag_conj
import Theorems.hex_1a.hex_c8.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_e_of_bd
import Theorems.hex_d4.hex_91.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_e_of_diag
import Theorems.hex_74.hex_fd.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_repX_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_48.hex_20.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_blockPoly_map
import Theorems.hex_b1.hex_f7.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_smul_mem_tSpan
import Theorems.hex_df.hex_36.Thm_P2M_Formalism_MainNotions_N_Inst_inR__of_inR_dfa3dab006a0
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (S : IdempotentChoiceData D.nd i) (hG : GoodCongruenceObjects D.nd r ρ π S) : InertiaElementIdempotentChoice D.nd (rN i r ρ π) π := by
  obtain ⟨hbd, hχ, hρ⟩ := normAt_rN i r ρ π
  have hG0 := hG
  obtain ⟨⟨heB, he1, heBB, he11, heB1, he1B, hrkB, hrk1⟩, hdec, hact, -, hg0, hε, ⟨hX0m, heX, hXe, hX0π⟩,
    ⟨hT, -, -, -, hcard⟩, hroots, ⟨hπ, -⟩, -⟩ := hG0
  obtain ⟨P, Q, hPQ, hQP, hc⟩ := conjK_self i r ρ π ⟨S.e, hdec⟩
  have hA' : ∀ g, (rO D.nd i (rN i r ρ π) π g).map (toK D.nd i) = P * (rO D.nd i r π g).map (toK D.nd i) * Q :=
    fun g => by
      have h := hc g
      beta_reduce at h
      rw [h, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  obtain ⟨heB', hmB⟩ := inR_phiC i r ρ π hA' heB
  obtain ⟨he1', hm1⟩ := inR_phiC i r ρ π hA' he1
  obtain ⟨hX0m', hmX⟩ := inR_phiC i r ρ π hA' hX0m
  have z := phiC_zero i π (P := P) (Q := Q)
  have heBB' := phiC_rel i π hQP heBB hmB hmB hmB
  have he11' := phiC_rel i π hQP he11 hm1 hm1 hm1
  have heB1' : phiC i π P Q S.eB * phiC i π P Q S.e1 = 0 := by
    rw [← z.2]
    exact phiC_rel i π hQP heB1 hmB hm1 z.1
  have he1B' : phiC i π P Q S.e1 * phiC i π P Q S.eB = 0 := by
    rw [← z.2]
    exact phiC_rel i π hQP he1B hm1 hmB z.1
  have heX' := phiC_rel i π hQP heX hmB hmX hmX
  have hXe' := phiC_rel i π hQP hXe hmX hmB hmX
  have hrk : ∀ (a : D.nd.X i → MatN D.nd i),
      (phiC i π P Q a π).map (toK D.nd i) = P * (a π).map (toK D.nd i) * Q →
      ∀ x, ((phiC i π P Q a x).map (toK D.nd i)).rank = ((a x).map (toK D.nd i)).rank := by
    intro a ha x
    by_cases hx : x = π
    · subst hx
      rw [ha, rank_conj P Q _ hPQ hQP]
    · rw [phiC_ne i π P Q a hx]
  have hrkB' : ∀ x, ((phiC i π P Q S.eB x).map (toK D.nd i)).rank = D.R.t := fun x => (hrk _ hmB x).trans (hrkB x)
  have hrk1' : ∀ x, ((phiC i π P Q S.e1 x).map (toK D.nd i)).rank = 1 := fun x => (hrk _ hm1 x).trans (hrk1 x)
  let e' : (Fin D.R.nV → KK D.nd i) ≃ₗ[KK D.nd i] ((Fin D.R.r → KK D.nd i) × (Fin D.R.t → KK D.nd i)) :=
    (matEquiv Q P hQP hPQ).trans S.e
  have he' : ∀ u, e' u = S.e (Q.mulVec u) := fun u => rfl
  have hΦ : ∀ γ u, e' ((mapM (toK D.nd i) (rO D.nd i (rN i r ρ π) π) γ).mulVec u) = Dg D.nd ρ π γ (e' u) := by
    intro γ u
    rw [he', he']
    show S.e (Q.mulVec (((rO D.nd i (rN i r ρ π) π γ).map (toK D.nd i)).mulVec u)) = _
    rw [hA', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
    exact hdec γ (Q.mulVec u)
  have hΨ : ∀ γ u, eG D.R.r D.R.t (KK D.nd i) ((mapM (toK D.nd i) (rO D.nd i (rN i r ρ π) π) γ).mulVec u) =
      Dg D.nd ρ π γ (eG D.R.r D.R.t (KK D.nd i) u) :=
    fun γ u => e_of_bd D.nd (rO D.nd i (rN i r ρ π) π γ) (hbd γ) (rhoO D.nd i ρ π γ) (hρ γ) _ (hχ γ) u
  have haB : InR' D.nd r S (fun x' => S.eB (S.p x')) := Inst.inR'_of_inR D.nd (r := r) hT heB
  have h3 : ∀ u, S.e (((S.eB π).map (toK D.nd i)).mulVec u) =
      (((S.ψρ (fun x' => S.eB (S.p x'))).map (toK D.nd i)).mulVec (S.e u).1,
        fun c => toK D.nd i (S.ψχ c (fun x' => S.eB (S.p x'))) * (S.e u).2 c) := by
    intro u
    have h := hact _ haB u
    beta_reduce at h
    rw [hπ] at h
    exact h
  have hconjv : ∀ (a : D.nd.X i → MatN D.nd i),
      (phiC i π P Q a π).map (toK D.nd i) = P * (a π).map (toK D.nd i) * Q →
      ∀ u, e' (((phiC i π P Q a π).map (toK D.nd i)).mulVec u) = S.e (((a π).map (toK D.nd i)).mulVec (Q.mulVec u)) := by
    intro a ha u
    rw [he', ha, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      ← Matrix.mulVec_mulVec]
  have h3' : ∀ u, e' (((phiC i π P Q S.eB π).map (toK D.nd i)).mulVec u) =
      (((S.ψρ (fun x' => S.eB (S.p x'))).map (toK D.nd i)).mulVec (e' u).1,
        fun c => toK D.nd i (S.ψχ c (fun x' => S.eB (S.p x'))) * (e' u).2 c) := by
    intro u
    rw [hconjv _ hmB u, h3, he']
  have hE : ∀ u, eG D.R.r D.R.t (KK D.nd i) (((phiC i π P Q S.eB π).map (toK D.nd i)).mulVec u) =
      (((S.ψρ (fun x' => S.eB (S.p x'))).map (toK D.nd i)).mulVec (eG D.R.r D.R.t (KK D.nd i) u).1,
        (eG D.R.r D.R.t (KK D.nd i) u).2) := by
    obtain ⟨Hm, hH⟩ := act_inR D.nd (rN i r ρ π) ρ π heB'
    have h := transfer e' (eG D.R.r D.R.t (KK D.nd i)) (fun u => ((phiC i π P Q S.eB π).map (toK D.nd i)).mulVec u)
      (fun z => (((S.ψρ (fun x' => S.eB (S.p x'))).map (toK D.nd i)).mulVec z.1,
        fun c => toK D.nd i (S.ψχ c (fun x' => S.eB (S.p x'))) * z.2 c)) Hm
      (hH e' hΦ) (hH _ hΨ) h3'
    intro u
    refine (h u).trans (Prod.ext rfl (funext fun c => ?_))
    show toK D.nd i (S.ψχ c (fun x' => S.eB (S.p x'))) * _ = _
    rw [Inst.psiChi_eB D.nd hG c, map_one, one_mul]
    rfl
  have heBπ : phiC i π P Q S.eB π = Matrix.diagonal fun a => if blk D.R a = 0 then (0 : D.nd.O i) else 1 := by
    have hD := eq_diag_of (r := D.R.r) (t := D.R.t) ((phiC i π P Q S.eB π).map (toK D.nd i)) _ hE (hrkB' π)
    apply Matrix.map_injective (IsFractionRing.injective (D.nd.O i) (KK D.nd i))
    show (phiC i π P Q S.eB π).map (toK D.nd i) =
      (Matrix.diagonal fun a => if blk D.R a = 0 then (0 : D.nd.O i) else 1).map (toK D.nd i)
    rw [hD, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    by_cases h0 : blkG D.R.r D.R.t a = 0 <;> simp [h0]
  have hX0π' : ∀ u, e' (((phiC i π P Q S.X0 π).map (toK D.nd i)).mulVec u) =
      ((0 : Fin D.R.r → KK D.nd i), fun c : Fin D.R.t =>
        toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) S.g0 : (D.nd.O i)ˣ) : D.nd.O i) * (e' u).2 c) := by
    intro u
    rw [hconjv _ hmX u, hX0π, he']
  have hX0std : ∀ u, eG D.R.r D.R.t (KK D.nd i) (((phiC i π P Q S.X0 π).map (toK D.nd i)).mulVec u) =
      ((0 : Fin D.R.r → KK D.nd i), fun c : Fin D.R.t =>
        toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) S.g0 : (D.nd.O i)ˣ) : D.nd.O i) * (eG D.R.r D.R.t (KK D.nd i) u).2 c) := by
    obtain ⟨Hm, hH⟩ := act_inR D.nd (rN i r ρ π) ρ π hX0m'
    exact transfer e' (eG D.R.r D.R.t (KK D.nd i)) (fun u => ((phiC i π P Q S.X0 π).map (toK D.nd i)).mulVec u)
      (fun z => ((0 : Fin D.R.r → KK D.nd i), fun c : Fin D.R.t =>
        toK D.nd i ((chiU D.nd i ((c : ℕ) + 1) S.g0 : (D.nd.O i)ˣ) : D.nd.O i) * z.2 c)) Hm
      (hH e' hΦ) (hH _ hΨ) hX0π'
  have hX0eq : phiC i π P Q S.X0 π =
      Matrix.diagonal fun a => if blk D.R a = 0 then 0 else rO D.nd i (rN i r ρ π) π S.g0 a a := by
    apply Matrix.map_injective (IsFractionRing.injective (D.nd.O i) (KK D.nd i))
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro u
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    apply (eG D.R.r D.R.t (KK D.nd i)).injective
    refine (hX0std u).trans (Eq.symm ((e_of_diag D.nd (fun a => rO D.nd i (rN i r ρ π) π S.g0 a a) u).trans
      (Prod.ext rfl (funext fun c => ?_))))
    show toK D.nd i (rO D.nd i (rN i r ρ π) π S.g0 (Fin.natAdd D.R.r c) (Fin.natAdd D.R.r c)) * _ = _
    rw [hχ]
  have he1π : ∀ a b, (blk D.R a ≠ 0 ∨ blk D.R b ≠ 0) → phiC i π P Q S.e1 π a b = 0 := by
    intro a b hab
    rcases hab with ha | hb
    · have h' : (phiC i π P Q S.eB π * phiC i π P Q S.e1 π) a b = 0 :=
        congrFun (congrFun (congrFun heB1' π) a) b
      rw [heBπ] at h'
      simpa [Matrix.diagonal_mul, ha] using h'
    · have h' : (phiC i π P Q S.e1 π * phiC i π P Q S.eB π) a b = 0 :=
        congrFun (congrFun (congrFun he1B' π) a) b
      rw [heBπ] at h'
      simpa [Matrix.mul_diagonal, hb] using h'
  let s' : D.nd.X i → MatN D.nd i :=
    phiC i π P Q S.X0 - phiC i π P Q S.eB * repX D.nd (rN i r ρ π) S.g0 * phiC i π P Q S.eB
  have hI : IdemHyp (D.nd.O i) (D.nd.T i) (repX D.nd (rN i r ρ π)) π (blk D.R) (phiC i π P Q S.eB)
      (phiC i π P Q S.e1) :=
    ⟨tSpan_of_inR D.nd (rN i r ρ π) heB', tSpan_of_inR D.nd (rN i r ρ π) he1', heBB', he11', heB1', he1B',
      hrkB', hrk1', heBπ, he1π⟩
  have hX0t := tSpan_of_inR D.nd (rN i r ρ π) hX0m'
  have hs : s' ∈ tSpan (D.nd.T i) (repX D.nd (rN i r ρ π)) := by
    have h1 := smul_mem_tSpan (D.nd.T i) (repX D.nd (rN i r ρ π)) (f := -1) (neg_mem (D.nd.T i).one_mem)
      (mul_mem_tSpan (D.nd.T i) (repX D.nd (rN i r ρ π))
        (mul_mem_tSpan (D.nd.T i) (repX D.nd (rN i r ρ π)) (tSpan_of_inR D.nd (rN i r ρ π) heB')
        (repX_mem D.nd (rN i r ρ π) S.g0)) (tSpan_of_inR D.nd (rN i r ρ π) heB'))
    have h2 := add_mem_tSpan (D.nd.T i) (repX D.nd (rN i r ρ π)) hX0t h1
    have e : s' = phiC i π P Q S.X0 + fun x => algebraMap (D.nd.O i) (D.nd.O i) ((-1 : D.nd.X i → D.nd.O i) x) •
        (phiC i π P Q S.eB * repX D.nd (rN i r ρ π) S.g0 * phiC i π P Q S.eB) x := by
      funext x
      simp [s', sub_eq_add_neg]
    rw [e]
    exact h2
  have hes : phiC i π P Q S.eB * s' = s' := by
    show phiC i π P Q S.eB * (phiC i π P Q S.X0 - phiC i π P Q S.eB * repX D.nd (rN i r ρ π) S.g0 * phiC i π P Q S.eB) = _
    rw [mul_sub, heX', ← mul_assoc, ← mul_assoc, heBB']
  have hse : s' * phiC i π P Q S.eB = s' := by
    show (phiC i π P Q S.X0 - phiC i π P Q S.eB * repX D.nd (rN i r ρ π) S.g0 * phiC i π P Q S.eB) * phiC i π P Q S.eB = _
    rw [sub_mul, hXe', mul_assoc (phiC i π P Q S.eB * repX D.nd (rN i r ρ π) S.g0), heBB']
  have hsπ : s' π = 0 := by
    show phiC i π P Q S.X0 π - phiC i π P Q S.eB π * rO D.nd i (rN i r ρ π) π S.g0 * phiC i π P Q S.eB π = 0
    rw [hX0eq, heBπ]
    exact sub_eq_zero.mpr (diag_conj (r := D.R.r) (t := D.R.t) (rO D.nd i (rN i r ρ π) π S.g0) (hbd S.g0)).symm
  refine ⟨S.g0, hg0, hε, phiC i π P Q S.eB, phiC i π P Q S.e1, s', hI, hs, hes, hse, hsπ, fun x => ?_⟩
  have hx : phiC i π P Q S.eB x * repX D.nd (rN i r ρ π) S.g0 x * phiC i π P Q S.eB x + s' x = phiC i π P Q S.X0 x := by
    show phiC i π P Q S.eB x * repX D.nd (rN i r ρ π) S.g0 x * phiC i π P Q S.eB x +
      (phiC i π P Q S.X0 x - phiC i π P Q S.eB x * repX D.nd (rN i r ρ π) S.g0 x * phiC i π P Q S.eB x) =
      phiC i π P Q S.X0 x
    abel
  rw [hx]
  have hbp : blockPoly ((phiC i π P Q S.eB x).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))))
      ((phiC i π P Q S.X0 x).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))) =
      blockPoly ((S.eB x).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i))))
        ((S.X0 x).map (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)))) := by
    by_cases hxπ : x = π
    · subst hxπ
      erw [hmB, hmX]
      exact blockPoly_conj P Q _ _ hPQ
    · rw [phiC_ne i π P Q _ hxπ, phiC_ne i π P Q _ hxπ]
  rw [hbp]
  have hne : 0 < Nat.card {x' // S.p x' = x} := by
    rw [hcard x]
    exact Nat.factorial_pos _
  obtain ⟨⟨x', hx'⟩⟩ := (Nat.card_pos_iff.mp hne).1
  subst hx'
  refine ⟨fun c => toK D.nd i (S.rr (1 + (c : ℕ)) x'),
    fun a b hab => rr_inj D.nd r ρ π hG x' (IsFractionRing.injective (D.nd.O i) (KK D.nd i) hab), ?_⟩
  rw [← blockPoly_map, blockPoly_eq, ← hroots x', prod_Icc_fin D.nd D.R.t, Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  try rfl
end Formalism.MainNotions.N.K.Norm
