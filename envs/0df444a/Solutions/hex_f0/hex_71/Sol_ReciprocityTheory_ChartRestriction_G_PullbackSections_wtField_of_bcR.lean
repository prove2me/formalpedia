-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtField_of_bcR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:36:11.67614+00:00
-- url     : https://prove2.me/submissions/96b8de5c-afce-41f4-8d12-670e0d0cdfc3

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
import Theorems.hex_73.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_frBor
import Theorems.hex_20.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_frMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_bcPtR
import Theorems.hex_93.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_tring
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z))
    (hA : TanAddSt Xo) (hG : BcGenRSt Xo c) (hL : BcLieRSt Xo c) : WtField Xo c := by
  intro a n f hf S _ _ t y y' hy hy' hb
  classical
  have key : ∀ (p q : TRing c.F) (φ : p.R →ₐ[c.F] S) (ψ : q.R →ₐ[c.F] S) (yp : FrPt Xo c p.R)
      (yq : FrPt Xo c q.R), FrMap φ yp y → FrMap ψ yq y' → ψ (f q yq) = wchar (ex Dw a n) t * φ (f p yp) := by
    intro p q φ ψ yp yq hp hq
    let cf : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → S := fun τ i => (hb.2.1 τ i).choose
    let g : (Ix Dw ⊕ Ix Dw ⊕ (Σ τ : E →+* ℂ, Fin (Dw.mult τ) × Fin (Dw.mult τ))) → S :=
      Sum.elim (fun i => (t i : S)) (Sum.elim (fun i => (((t i)⁻¹ : Sˣ) : S)) (fun k => cf k.1 k.2.1 k.2.2))
    obtain ⟨r, α, χ, gr, hinj, hχα, hgr⟩ := wtfA_tring p φ g
    have hg1 : ∀ i, χ (gr (.inl i)) = t i := fun i => hgr _
    have hg2 : ∀ i, χ (gr (.inr (.inl i))) = (((t i)⁻¹ : Sˣ) : S) := fun i => hgr _
    let t₀ : Ix Dw → r.Rˣ := fun i => ⟨gr (.inl i), gr (.inr (.inl i)),
      hinj (by rw [map_mul, hg1, hg2, map_one, Units.mul_inv]),
      hinj (by rw [map_mul, hg1, hg2, map_one, Units.inv_mul])⟩
    let M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) r.R :=
      fun τ i j => gr (.inr (.inr ⟨τ, i, j⟩))
    have hM : ∀ τ i j, χ (M τ i j) = cf τ i j := fun τ i j => hgr _
    have ht : ∀ i, χ (t₀ i : r.R) = t i := hg1
    have hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩) := fun τ i =>
      hinj (by rw [hM, ht]; exact (hb.2.1 τ i).choose_spec.1)
    have hlow : ∀ τ i j, i < j → M τ i j = 0 := fun τ i j hij =>
      hinj (by rw [hM, map_zero]; exact (hb.2.1 τ i).choose_spec.2.1 j hij)
    have hz := frMap_bcPtR hG hL p α yp
    have hz' := wtf_frMap hA hp hb hχα hz t₀ M hd hlow ht cf (fun τ i => (hb.2.1 τ i).choose_spec.2.2) hM
    have hbor := wtf_frBor hA (bcPtR hG hL p α yp) t₀ M hd hlow
    rw [hW f hf.1 S q r ψ χ yq _ y' hq hz', hf.2 r t₀ _ _ hbor, map_mul, hf.1 p r α yp _ hz,
      ← AlgHom.comp_apply, hχα]
    congr 1
    simp only [wchar, map_prod, map_pow, ht]
  unfold evR evalAt
  rw [dif_pos hy, dif_pos hy']
  exact key _ _ _ _ _ _ hy.choose_spec.choose_spec.choose_spec hy'.choose_spec.choose_spec.choose_spec
end ReciprocityTheory.ChartRestriction.G.PullbackSections
