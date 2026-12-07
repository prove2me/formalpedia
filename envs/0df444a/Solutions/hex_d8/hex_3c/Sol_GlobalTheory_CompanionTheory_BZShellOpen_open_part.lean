-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShellOpen.open_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:35.292927+00:00
-- url     : https://prove2.me/submissions/c13a973e-587b-4117-931d-01ee393de13a

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_10.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_41.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
import Theorems.hex_f6.hex_47.Thm_GlobalTheory_CompanionTheory_BZShellOpen_gp_iter
import Theorems.hex_58.hex_fd.Thm_GlobalTheory_CompanionTheory_BZShellOpen_pg_iter
import Theorems.hex_c0.hex_be.Thm_GlobalTheory_CompanionTheory_BZShellOpen_dN_gres_vanish
import Theorems.hex_bf.hex_fe.Thm_GlobalTheory_CompanionTheory_BZShellOpen_finrank_iterN
import Theorems.hex_d8.hex_62.Thm_GlobalTheory_CompanionTheory_BZShellOpen_gp_triv
import Theorems.hex_68.hex_6c.Thm_GlobalTheory_CompanionTheory_BZShellOpen_gres_cast
import Theorems.hex_4e.hex_32.Thm_GlobalTheory_CompanionTheory_BZShellOpen_irr_cast
import Theorems.hex_1f.hex_cc.Thm_GlobalTheory_CompanionTheory_BZShellOpen_cusp_cast
import Theorems.hex_54.hex_0b.Thm_GlobalTheory_CompanionTheory_BZShellOpen_mcast_pg
import Theorems.hex_fa.hex_3f.Thm_GlobalTheory_CompanionTheory_BZShellOpen_mcast_gp
import Theorems.hex_90.hex_73.Thm_GlobalTheory_CompanionTheory_BZShellOpen_model
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_8f.hex_0d.Thm_GlobalTheory_CompanionTheory_BZRes_resSeq
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_1b.hex_f5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_gcast
import Theorems.hex_36.hex_7d.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_iterN
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_isSmooth_prod
import Theorems.hex_36.hex_57.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_iterN
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_of_mext
import Theorems.hex_4c.hex_47.Thm_GlobalTheory_CompanionTheory_LeibOrd_eint
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_gres
import Theorems.hex_3c.hex_64.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_mcast
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodGPn
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodPGn
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_53.hex_84.Thm_GlobalTheory_Published_BesselUniquenessReal_model
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_c0.hex_9a.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_prod
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShellOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.LocGL GlobalTheory.BZSeg
open GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirLevi GlobalTheory.CompanionTheory.BZOnto.PerpSmall
open GlobalTheory.CompanionTheory.LeibOrd.Main
namespace GlobalTheory.CompanionTheory.BZShellOpen
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (m : ℕ) (a b : GRep k (m + 1))
    (hs : IsSmooth a.ρ) (hb : IsSmooth b.ρ) (hi : a.ρ.IsIrreducible) (hcu : IsCuspidal a.ρ),
    ∃ ι : SchF k (m + 1) b.V →ₗ[ℂ] (Rm ψ a b).V, Function.Injective ι ∧
      (∀ x f, ι (shiftF x f) = (Rm ψ a b).ρ (uM (m + 1) x) (ι f)) ∧
      (∀ g f, ι (actF (b.tw (-1 / 2)).ρ g f) = (Rm ψ a b).ρ (levi k (m + 1) g) (ι f)) ∧
      ∀ x v, (Rm ψ a b).ρ (uM (m + 1) x) v - v ∈ LinearMap.range ι := by
  intro k _ _ _ _ ψ hc h1 m a b hs hb hi hcu
  have e0 : m = 0 + m := by omega
  have e1 : m + 1 = 0 + m + 1 := by omega
  have sa' : IsSmooth (a.cast e1).ρ := isSmooth_gcast e1 hs
  have sb' : IsSmooth (b.cast e1).ρ := isSmooth_gcast e1 hb
  have sga : IsSmooth (gres (a.cast e1)).ρ := isSmooth_gres sa'
  have sgb : IsSmooth (gres (b.cast e1)).ρ := isSmooth_gres sb'
  have hx := GlobalTheory.CompanionTheory.BZRes.resSeq k m m ((m + 1) + m) (by omega) a b hs hb
  have ses := ses_iterN ψ hc m (n := m + 1) (isSmooth_mcast _ (isSmooth_prodPGn _ _))
    (isSmooth_gres (isSmooth_gcast _ (isSmooth_prod _ _))) (isSmooth_mcast _ (isSmooth_prodGPn _ _)) (ses_of_mext hx)
  have hτ₀ : IsSmooth (iterN ψ m (gres (a.cast e1))).ρ := isSmooth_iterN ψ m sga
  have hfin := finrank_iterN ψ hc h1 (a.cast e1) sa' (irr_cast e1 a hi) (cusp_cast e1 a hcu)
  have isoA : MIso (iterN ψ m (mcast (by omega : m + (m + 1) = (m + 1) + m) (prodPGn (gres a) b)))
      (mcast (by omega : 0 + (m + 1) = m + 1) (prodPGn (iterN ψ m (gres (a.cast e1))) b)) := by
    rw [mcast_pg e0 (gres a) b (by omega) (by omega : (0 + m) + (m + 1) = (m + 1) + m), ← gres_cast e0 e1 a]
    exact pg_iter ψ hc h1 m 0 m (gres (a.cast e1)) b (m + 1) (by omega) (by omega) sga hb
      (fun i n' e hi' => dN_gres_vanish ψ (a.cast e1) (cusp_cast e1 a hcu) i n' e (by omega))
  have isoC : MIso (iterN ψ m (mcast (by omega : (m + 1) + m = (m + 1) + m) (prodGPn a (gres b))))
      (prodGPn (m := m + 1) (j := 0) a (iterN ψ m (gres (b.cast e1)))) := by
    rw [mcast_gp e0 a (gres b) (by omega) (by omega : (m + 1) + (0 + m) = (m + 1) + m), ← gres_cast e0 e1 b]
    exact gp_iter ψ hc h1 m 0 (m + 1) a (gres (b.cast e1)) (m + 1) rfl (by omega) hs sgb
  obtain ⟨f, g, hf, hg, hinj, hsurj, hex⟩ := ses
  obtain ⟨eA⟩ := isoA
  obtain ⟨eC⟩ := isoC
  obtain ⟨e, he1, he2⟩ := model (m + 1) (by omega) (iterN ψ m (gres (a.cast e1))) b hτ₀ hb hfin
  refine ⟨f ∘ₗ eA.symm.toLinearEquiv.toLinearMap ∘ₗ e.toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact hinj.comp (eA.symm.toLinearEquiv.injective.comp e.injective)
  · intro x φ
    show f (eA.symm (e (shiftF x φ))) = _
    rw [he1, eint eA.symm, hf]
    rfl
  · intro x φ
    exact (congrArg (fun z => f (eA.symm z)) (he2 x φ)).trans ((congrArg f (eint eA.symm _ _)).trans (hf _ _))
  · intro x v
    have h0 : (Rm ψ a b).ρ (uM (m + 1) x) v - v ∈ LinearMap.ker g := by
      have h4 : g ((Rm ψ a b).ρ (uM (m + 1) x) v) = g v := by
        refine (hg _ _).trans ?_
        apply eC.toLinearEquiv.injective
        exact (eint eC _ _).trans (gp_triv a _ x _)
      exact (map_sub g _ _).trans (sub_eq_zero.2 h4)
    obtain ⟨w, hw⟩ := hex.ge h0
    obtain ⟨φ, hφ⟩ := e.surjective (eA w)
    refine ⟨φ, ?_⟩
    exact (congrArg (fun z => f (eA.symm z)) hφ).trans ((congrArg f (Representation.Equiv.symm_apply_apply eA w)).trans hw)
end GlobalTheory.CompanionTheory.BZShellOpen
