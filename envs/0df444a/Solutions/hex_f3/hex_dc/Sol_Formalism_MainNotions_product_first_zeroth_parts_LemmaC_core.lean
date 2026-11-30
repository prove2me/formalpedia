-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.LemmaC_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:00:30.267257+00:00
-- url     : https://prove2.me/submissions/2fd1d33f-cfaf-479c-811a-43c77179ed0a

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_49.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_mem_ramSub
import Theorems.hex_6f.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_unif
import Theorems.hex_64.hex_b9.Thm_Formalism_MainNotions_product_first_zeroth_parts_S_fg
import Theorems.hex_b4.hex_04.Thm_Formalism_MainNotions_product_first_zeroth_parts_map_unit_smul
import Theorems.hex_2f.hex_23.Thm_Formalism_MainNotions_product_first_zeroth_parts_UR_spec
import Theorems.hex_fc.hex_d4.Thm_Formalism_MainNotions_product_first_zeroth_parts_DR_spec
import Theorems.hex_26.hex_e7.Thm_Formalism_MainNotions_product_first_zeroth_parts_emb_smulR
import Theorems.hex_10.hex_74.Thm_Formalism_MainNotions_product_first_zeroth_parts_finrank_S_le
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_47.hex_4a.Thm_Formalism_HermitianLattices_RamifiedHeckeModels_lemma_c_twist_ramified
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (hR : Rat0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (v) (n0 : ℕ)
    (hSB : ∀ x ∈ (D.fm u).S 0 w, (((D.mem u).A.T : ℕ) : Ow D w) ^ n0 • x ∈ (D.fm u).Bw 0 w v)
    (hUB : Into D u w (Uop D u 0 v) ((D.fm u).Bw 0 w v) ((D.fm u).S 0 w))
    (hDS : Into D u w (Dop D u 0 v) ((D.fm u).S 0 w) ((D.fm u).Bw 0 w v))
    (ram : ∀ φ ∈ MramI D u 0, Uop D u 0 v φ ∈ MramI D u 0 ∧ Dop D u 0 v φ ∈ MramI D u 0 ∧
      Uop D u 0 v (Dop D u 0 v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) • φ) :
    Module.length (Ow D w) (Sram D u w ⧸
        ((Sram D u w).map ((((D.mem u).A.T : ℕ) : Ow D w) ^ n0 • UR hR w v)).comap (Sram D u w).subtype) ≤
      Module.length (Ow D w) ((D.fm u).Bw 0 w v ⧸
        (((D.fm u).S 0 w).map ((((D.mem u).A.T : ℕ) : Ow D w) ^ n0 • (LinearMap.id : Vl D u 0 →ₗ[Ow D w] Vl D u 0))).comap
          ((D.fm u).Bw 0 w v).subtype) + ((D.what₂.places.ramIdx w * ((D.R.k - 1) * D.duS u) : ℕ) : ℕ∞) := by
  have hdvr := D.intW_dvr w
  obtain ⟨ϖ, hϖ, ε, hT⟩ := exists_unif (u := u) w hw
  have hTn : ∀ n : ℕ, (((D.mem u).A.T : ℕ) : Ow D w) ^ n =
      ((ε ^ n : (Ow D w)ˣ) : Ow D w) * ϖ ^ (D.what₂.places.ramIdx w * n) := by
    intro n; rw [hT, mul_pow, ← pow_mul, Units.val_pow_eq_pow_val]
  have hfin : Module.Finite (Ow D w) ((D.fm u).S 0 w) := Module.Finite.iff_fg.2 (S_fg 0 w)
  have htf : Module.IsTorsionFree (Ow D w) (Vl D u 0) :=
    Module.IsTorsionFree.of_smul_eq_zero (fun r x h => by
      rw [Subring.smul_def] at h
      rcases smul_eq_zero.mp h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h)
  have hfree : Module.Free (Ow D w) ((D.fm u).S 0 w) := inferInstance
  let c : (Ow D w)ˣ := (ε ^ (D.R.k - 1))⁻¹
  have core := Formalism.HermitianLattices.RamifiedHeckeModels.lemma_c_twist_ramified (Ow D w) ϖ hϖ (Vl D u 0)
    ((D.fm u).ramSub.restrictScalars (Ow D w)) ((D.fm u).S 0 w) ((D.fm u).Bw 0 w v) (UR hR w v)
    ((c : Ow D w) • DR hR w v) (D.what₂.places.ramIdx w * (D.R.k - 1)) (D.what₂.places.ramIdx w * n0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfree hfin
  · rw [hTn n0, mul_smul, mul_smul, map_unit_smul, map_unit_smul]
    refine le_trans core (add_le_add_right ?_ _)
    have := finrank_S_le (u := u) w
    have h2 : D.what₂.places.ramIdx w * (D.R.k - 1) * Module.finrank (Ow D w) ((D.fm u).S 0 w) ≤
        D.what₂.places.ramIdx w * ((D.R.k - 1) * D.duS u) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    exact_mod_cast h2
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hSB x hx
    rw [hTn n0, mul_smul] at h1
    have h2 := ((D.fm u).Bw 0 w v).smul_mem (((ε ^ n0)⁻¹ : (Ow D w)ˣ) : Ow D w) h1
    rwa [smul_smul, Units.inv_mul, one_smul] at h2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hUB x hx
    rwa [← (D.fm u).emb_inj 0 (hy'.trans (UR_spec hR w v x).symm)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hDS x hx
    rw [LinearMap.smul_apply, ← (D.fm u).emb_inj 0 (hy'.trans (DR_spec hR w v x).symm)]
    exact Submodule.smul_mem _ _ hy
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_ramSub.mpr (by rw [UR_spec]; exact (ram _ (mem_ramSub.mp hx)).1)
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    exact mem_ramSub.mpr (by rw [DR_spec]; exact (ram _ (mem_ramSub.mp hx)).2.1)
  · intro x hx
    have hne : ((ϖ : Ow D w) : D.what₂.LL) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
    have hx' : ((ϖ : Ow D w) : D.what₂.LL) • x ∈ (D.fm u).ramSub := hx
    exact ((D.fm u).ramSub.smul_mem_iff hne).1 hx'
  · intro s hs
    have h1 : UR hR w v (DR hR w v s) = (((D.mem u).A.T : ℕ) : Ow D w) ^ (D.R.k - 1) • s := by
      apply (D.fm u).emb_inj 0
      rw [UR_spec, DR_spec, (ram _ (mem_ramSub.mp hs.2)).2.2, emb_smulR, D.R.N_zero]
      simp
    rw [LinearMap.smul_apply, map_smul, h1, hTn, smul_smul, ← mul_assoc]
    show ((((ε ^ (D.R.k - 1))⁻¹ : (Ow D w)ˣ) : Ow D w) * _ * _) • s = _
    rw [Units.inv_mul, one_mul]
end Formalism.MainNotions.product_first_zeroth_parts
