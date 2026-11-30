-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.exists_smul_mem_homL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:24.2014+00:00
-- url     : https://prove2.me/submissions/2ab6f48e-5f90-4b36-9072-4855f5c30f7b

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
  {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution (ρ : D.host.E →+* ℂ_[p]) (hL : L.FG) {P : Matrix (Fin N) (Fin N) D.host.E}
    {P' : Matrix (Fin N') (Fin N') D.host.E} (hP : LocBasisW D ρ L P) (hP' : LocBasisW D ρ L' P') (a : Fin N) (b : Fin N') :
    ∃ s : D.host.E, ‖ρ s‖ = 1 ∧ (Matrix.of fun i j => s * (P' i b * P⁻¹ a j)) ∈ homL D L L' := by
  classical
  obtain ⟨T, hT⟩ := hL
  obtain ⟨s', hs', hb⟩ := hP'.2.1 b
  have hx : ∀ x : T, ∃ s : 𝓞 D.host.E, ‖ρ (s : D.host.E)‖ = 1 ∧ ∃ c : 𝓞 D.host.E,
      (s : D.host.E) * (P⁻¹.mulVec x) a = c := by
    intro x
    obtain ⟨s, hs, c, hc⟩ := hP.2.2 x (hT ▸ Submodule.subset_span x.2)
    refine ⟨s, hs, c a, ?_⟩
    have h1 : (s : D.host.E) • (x : Fin N → D.host.E) = P.mulVec fun j => (c j : D.host.E) := by
      funext i
      have := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply] at this
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct]
      refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_comm]; rfl
    have h2 : P⁻¹.mulVec ((s : D.host.E) • (x : Fin N → D.host.E)) = fun j => (c j : D.host.E) := by
      rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hP.1), Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at h2
    exact congrFun h2 a
  choose s hs c hc using hx
  have hall : ∀ x ∈ L, ∃ c : 𝓞 D.host.E, ((∏ t, s t : 𝓞 D.host.E) : D.host.E) * (P⁻¹.mulVec x) a = c := by
    intro x hxL
    rw [← hT] at hxL
    induction hxL using Submodule.span_induction with
    | mem x hx =>
      refine ⟨(∏ t ∈ Finset.univ.erase (⟨x, hx⟩ : T), s t) * c ⟨x, hx⟩, ?_⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨x, hx⟩ : T))]
      have := hc ⟨x, hx⟩
      simp only [map_mul, RingOfIntegers.coe_eq_algebraMap] at this ⊢
      rw [mul_assoc, this]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      refine ⟨c1 + c2, ?_⟩
      rw [Matrix.mulVec_add, Pi.add_apply, mul_add, h1, h2]
      simp
    | smul r x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      refine ⟨r * c1, ?_⟩
      have : r • x = (r : D.host.E) • x := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, h1]
      simp
  refine ⟨((∏ t, s t : 𝓞 D.host.E) : D.host.E) * s', ?_, Submodule.subset_span fun x hxL => ?_⟩
  · rw [map_mul, norm_mul, hs', mul_one]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod] at hs ⊢
    exact Finset.prod_eq_one fun t _ => hs t
  · obtain ⟨c1, h1⟩ := hall x hxL
    convert L'.smul_mem c1 hb using 1
    funext i
    have : (c1 • s' • P'.transpose b) i = (c1 : D.host.E) * ((s' : D.host.E) * P' i b) := rfl
    rw [this, ← h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
end GlobalTheory.Proof.DirectionalDerivative
