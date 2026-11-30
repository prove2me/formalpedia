-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.w_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:02.630856+00:00
-- url     : https://prove2.me/submissions/4342252e-aca9-4747-a39a-4c1c00d80ed9

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d5.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_aeval_mapQ
import Theorems.hex_60.hex_f5.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_filtered_product
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_6e.hex_08.Thm_Formalism_WindowSums_arc_Lagrange
import Theorems.hex_6b.hex_a0.Thm_Formalism_ZetaNonvanishing_ARCV_range_sdiff_range
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    (γ ϖ : Module.End R V) (V₂ N' : Submodule R V) (a : ℕ) (c d : R)
    (hinj : Function.Injective ϖ) (hst : ∀ x ∈ N', ϖ x ∈ N') (hin : ∀ x ∈ V₂, (ϖ ^ a) x ∈ N')
    (hV : ∀ (i : ℕ), ∀ x ∈ V₂, ∃ y ∈ V₂, γ ((ϖ ^ i) x) - c ^ i • (ϖ ^ i) x = (ϖ ^ (i + 1)) y)
    (hN : ∀ (i : ℕ), ∀ x ∈ N', ∃ y ∈ N', γ ((ϖ ^ i) x) - c ^ i • (ϖ ^ i) x = (ϖ ^ (i + 1)) y)
    (hd : ∀ k ∈ Finset.range (2 * a), (∏ m ∈ (Finset.range (2 * a)).erase k, (c ^ k - c ^ m)) ∣ d)
    (hd0 : d ≠ 0) : ∀ x ∈ V₂, d • x ∈ N' := by
  intro x hx
  set W : Submodule R V := N'.map (ϖ ^ a) with hWdef
  have hW : W ≤ W.comap γ := by
    rintro w ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyy⟩ := hN a z hz
    have e : γ ((ϖ ^ a) z) = (ϖ ^ a) (c ^ a • z + ϖ y) := by
      have e0 : (ϖ ^ a) (ϖ y) = (ϖ ^ (a + 1)) y := by rw [pow_succ, Module.End.mul_apply]
      rw [map_add, map_smul, e0, ← hyy]; abel
    show γ ((ϖ ^ a) z) ∈ W
    rw [e]
    exact ⟨_, N'.add_mem (N'.smul_mem _ hz) (hst y hy), rfl⟩
  have h1 : Polynomial.aeval γ (∏ i ∈ Finset.range a, (Polynomial.X - Polynomial.C (c ^ i)))
      ((ϖ ^ a) x) ∈ W := by
    have := Formalism.IrreducibleCountingLemmas.WindowSums.filtered_product R V γ (fun i => N'.map (ϖ ^ i)) (fun i => c ^ i) 0 a
      (by
        rintro i _ _ w ⟨z, hz, rfl⟩
        obtain ⟨y, hy, hyy⟩ := hN i z hz
        exact ⟨y, hy, hyy.symm⟩)
      ((ϖ ^ a) x) ⟨(ϖ ^ a) x, hin x hx, by simp⟩
    rw [Finset.range_eq_Ico]
    rw [zero_add] at this
    exact this
  have h2 : Polynomial.aeval γ (∏ i ∈ Finset.Ico a (2 * a), (Polynomial.X - Polynomial.C (c ^ i)))
      ((ϖ ^ a) x) ∈ W := by
    have := Formalism.IrreducibleCountingLemmas.WindowSums.filtered_product R V γ (fun i => V₂.map (ϖ ^ i)) (fun i => c ^ i) a a
      (by
        rintro i _ _ w ⟨z, hz, rfl⟩
        obtain ⟨y, hy, hyy⟩ := hV i z hz
        exact ⟨y, hy, hyy.symm⟩)
      ((ϖ ^ a) x) ⟨x, hx, rfl⟩
    rw [two_mul]
    obtain ⟨t, ht, hte⟩ := this
    rw [← hte, pow_add, Module.End.mul_apply]
    exact ⟨_, hin t ht, rfl⟩
  have hinjOn : Set.InjOn (fun k => c ^ k) (↑(Finset.range (2 * a)) : Set ℕ) := by
    intro k hk m hm hkm
    by_contra hne
    have hkm' : c ^ k = c ^ m := hkm
    have hdk := hd k (Finset.mem_coe.1 hk)
    have hz : ∏ j ∈ (Finset.range (2 * a)).erase k, (c ^ k - c ^ j) = 0 :=
      Finset.prod_eq_zero (i := m) (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_coe.1 hm⟩)
        (by rw [hkm', sub_self])
    rw [hz, zero_dvd_iff] at hdk
    exact hd0 hdk
  have hL := Formalism.WindowSums.arc_Lagrange R (V ⧸ W) (W.mapQ W γ hW) (Finset.range (2 * a)) (Finset.range a)
    (fun k => c ^ k) d (W.mkQ ((ϖ ^ a) x)) (by intro k hk; simp only [Finset.mem_range] at hk ⊢; omega) hinjOn
    (by rw [Formalism.IrreducibleCountingLemmas.WindowSums.aeval_mapQ]; exact (Submodule.Quotient.mk_eq_zero W).mpr h1)
    (by
      rw [Formalism.ZetaNonvanishing.ARCV.range_sdiff_range, Formalism.IrreducibleCountingLemmas.WindowSums.aeval_mapQ]
      exact (Submodule.Quotient.mk_eq_zero W).mpr h2)
    hd
  rw [← map_smul] at hL
  obtain ⟨x', hx', hxx⟩ := (Submodule.Quotient.mk_eq_zero W).mp hL
  rw [← map_smul] at hxx
  have hinja : Function.Injective (ϖ ^ a) := by
    rw [Module.End.coe_pow]; exact hinj.iterate a
  rw [← hinja hxx]
  exact hx'
end Formalism.MainNotions.N.Ln34
