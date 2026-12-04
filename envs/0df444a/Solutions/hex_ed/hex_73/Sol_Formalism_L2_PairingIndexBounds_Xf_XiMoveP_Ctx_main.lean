-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:24.155619+00:00
-- url     : https://prove2.me/submissions/a97a0a1b-6f53-454f-82f3-2c63324e1f14

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_78.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_trans
import Theorems.hex_94.hex_48.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_lift_inj
import Theorems.hex_9c.hex_5b.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_onto
import Theorems.hex_35.hex_38.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_S_in
import Theorems.hex_88.hex_1d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_S_out
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_count
import Theorems.hex_e4.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_final_alg
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5f.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_term_out
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Ctx
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    (hS : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.SemiChar (tor0 D cc δ) La) {th : VC D N N' → ℂ}
    (hth : th ∈ ThSp D (tor0 D cc δ) La₁)
    (hW : ∀ x ∈ La, wPh D (tor0 D cc δ) p x = al D (tor0 D cc δ) x) (z : VC D N N') :
    Iop D (tor0 D cc δ) La₁ La th z =
      ((Real.sqrt ((La₁.addSubgroupOf La).index : ℝ) : ℝ) : ℂ) * (((p : ℂ) ^ (n * r))⁻¹ *
        ∑ a : Fin r → Fin (p ^ n), PhiR Φ a * ∑ y : Fin r → Fin (p ^ n),
          Ex ((sg : ℝ) * (Hf D (tor0 D cc δ) (cv D cc δ b₁ (lyc D p n ε y)) (cv D cc δ b₁ (vac D a))).im) *
            Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y)) th z) := by
  classical
  set P : (Fin r → Fin (p ^ n)) → Prop := fun y => cv D cc δ b₁ (lyc D p n ε y) ∈ La with hP
  let f : {y // P y} → La ⧸ La₁.addSubgroupOf La := fun y =>
    ((⟨cv D cc δ b₁ (lyc D p n ε y.1), y.2⟩ : La) : La ⧸ La₁.addSubgroupOf La)
  have hbij : Function.Bijective f := by
    constructor
    · intro y y' hyy
      simp only [f] at hyy
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hyy
      apply Subtype.ext
      symm
      apply lift_inj X.h₁ X.id
      have : cv D cc δ b₁ (lyc D p n ε y'.1) - cv D cc δ b₁ (lyc D p n ε y.1) =
          -cv D cc δ b₁ (lyc D p n ε y.1) + cv D cc δ b₁ (lyc D p n ε y'.1) := by abel
      rw [this]
      exact hyy
    · intro q
      induction q using QuotientAddGroup.induction_on with | H v => ?_
      obtain ⟨y, hy1, hy2⟩ := X.onto v.2
      refine ⟨⟨y, hy2⟩, ?_⟩
      simp only [f]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have : (v : VC D N N') - cv D cc δ b₁ (lyc D p n ε y) =
          -cv D cc δ b₁ (lyc D p n ε y) + (v : VC D N N') := by abel
      rw [this] at hy1
      exact hy1
  have hidx : (La₁.addSubgroupOf La).index = (Finset.univ.filter P).card := by
    unfold AddSubgroup.index
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ∑ᶠ q : La ⧸ La₁.addSubgroupOf La,
      al D (tor0 D cc δ) ((Quotient.out q : La) : VC D N N') *
        U D (tor0 D cc δ) ((Quotient.out q : La) : VC D N N') th z =
      ∑ y ∈ Finset.univ.filter P, Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y)) th z := by
    rw [← finsum_eq_of_bijective (f := fun y : {y // P y} =>
      Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y.1)) th z) f hbij (fun y => by
        simp only [f]
        rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.term_out (tor0 D cc δ) hS hth]
        unfold Wop
        rw [hW _ y.2]), finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (Finset.univ.filter P) (by simp)
      (fun y => Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y)) th z)).symm
  have hp0 : (p : ℂ) ^ (n * r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hfin := final_alg P (Ssum D cc δ b₁ ε Φ sg)
    (fun y => Wop D (tor0 D cc δ) p (cv D cc δ b₁ (lyc D p n ε y)) th z)
    (∑ a : Fin r → Fin (p ^ n), PhiR Φ a) ((p : ℂ) ^ (n * r)) hp0 (fun y hy => X.S_in sg hy)
    (fun y hy => X.S_out hsg hy) (X.count hsg)
  unfold Iop
  rw [hsum, hidx]
  refine Eq.trans ?_ (hfin.trans ?_)
  · rfl
  · congr 2
    unfold Ssum
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    ring
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
