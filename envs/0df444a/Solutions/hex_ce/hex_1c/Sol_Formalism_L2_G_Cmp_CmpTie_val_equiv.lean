-- Prove2me | solution 1 for Formalism.L2.G.Cmp.CmpTie.val_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:30.637821+00:00
-- url     : https://prove2.me/submissions/34487095-4616-464b-b840-b302e0afe579

import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Theorems.hex_1a.hex_0a.Thm_Formalism_L2_G_Cmp_colSpan_map
import Theorems.hex_54.hex_4b.Thm_Formalism_L2_G_Cmp_LocAt_isPt_smul
import Theorems.hex_07.hex_af.Thm_Formalism_L2_G_Cmp_atInf_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2f.hex_f4.Thm_Formalism_L2_G_Cmp_evC_blk
import Theorems.hex_f7.hex_b0.Thm_Formalism_L2_G_Cmp_unit_of_std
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}
namespace Formalism.L2.G.Cmp
namespace CmpTie
theorem _root_.solution {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {tE : Tau → E →+* LL}
    {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
    {V cls : Type} {embV : V → cls → Frames (gramC J emb) → ℂ} {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
    {cmp : V → G.Fn} (K : CmpTie S emb embLL tE G e A pos embV yc cmp)
    (htE : ∀ τ x, embLL (tE τ x) = emb τ x) (hBs : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1) (hA : A.ActB)
    (x : V) (i : G.comp) (L : G.P.Tup) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    (γ : (G.lev i).Γ) (hγ : A.gamI i γ ∈ UJ (σ : E →+* E) J) (κ : S.U) (hκ : A.IsAway i γ κ.1)
    (c : cls) (γ₀ : GL (Fin n) E) (hγ₀ : γ₀ ∈ UJ (σ : E →+* E) J) (κ₀ : S.U)
    (hpt : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * (yc c).1 * κ₀.1))
    (z z₁ z₂ : Frames (gramC J emb)) (h1 : IsTr (atInf emb (A.gamI i γ)) z₁ z) (h2 : IsTr (atInf emb γ₀) z₂ z₁) :
    (S.chi κ : ℂ) * evC G.P A.rk pos (gramC J emb) (crdB emb A.B)
        (MvPolynomial.map embLL (K.val x i ((G.lev i).smul γ L))) z =
      evC G.P A.rk pos (gramC J emb) (crdB emb A.B)
        (MvPolynomial.map embLL (natActR G.P LL (blkLL A σ tE pos (A.gamI i γ)) (K.val x i L))) z := by
  rw [evC_blk A tE pos emb embLL htE (A.gamI i γ) (unit_of_std A.B _ hBs hγ) (gramC J emb) z₁ z h1,
    K.val_emb x i L g hL c γ₀ hγ₀ κ₀ hpt z₁ z₂ h2]
  have hL' : ∀ v, (G.lev i).smul γ L v = colSpan (G.P.W v)
      (((G.lev i).act v γ * g v : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
        Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := by
    intro v
    show (L v).map _ = _
    rw [hL v, colSpan_map]
    rfl
  have hpt' : A.IsPt i (fun v => (G.lev i).act v γ * g v)
      (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ * γ₀) * (yc c).1 * (κ₀ * κ⁻¹ : S.U).1) := by
    have := A.isPt_smul hA i g _ κ.1 hpt γ hκ
    have e1 : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ * γ₀) * (yc c).1 * (κ₀ * κ⁻¹ : S.U).1 =
        bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) *
          (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * (yc c).1 * κ₀.1) * (κ.1)⁻¹ := by
      rw [map_mul]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    rw [e1]
    exact this
  have h3 : IsTr (atInf emb ((A.gamI i γ * γ₀ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) z₂ z := by
    intro τ
    rw [h1 τ, h2 τ, ← Matrix.mul_assoc, Units.val_mul, atInf_mul]
  rw [K.val_emb x i _ _ hL' c (A.gamI i γ * γ₀) (Subgroup.mul_mem _ hγ hγ₀) (κ₀ * κ⁻¹) hpt' z z₂ h3, ← mul_assoc]
  congr 1
  rw [← Units.val_mul, ← map_mul]
  simp
end CmpTie
end Formalism.L2.G.Cmp
