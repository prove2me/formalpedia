-- Prove2me | solution 1 for GlobalTheory.Mem.R3.GoodBC.wgood_bc_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T09:50:15.596558+00:00
-- url     : https://prove2.me/submissions/9ccb7b87-7b3b-4e58-9b43-af7c7914d44d

import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Forms
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_49.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanCw
import Theorems.hex_17.hex_25.Thm_GlobalTheory_Mem_R3_GoodBC_wgood_bc
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3e.hex_8f.Thm_GlobalTheory_Mem_R3_Rw_ExtN_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GoodBC
open Formalism.IndefR.Arith Module
namespace GlobalTheory.Mem.R3.GoodBC
theorem _root_.solution {LL LL' Ks Ks' : Type} [Field LL] [NumberField LL] [Field LL'] [NumberField LL'] [Field Ks] [NumberField Ks]
    [Field Ks'] [NumberField Ks'] [Algebra Ks LL] [Algebra Ks' LL'] {n n' : ℕ} (hn : n = n')
    [Module Ks (Fin n → LL)] [IsScalarTower Ks LL (Fin n → LL)] [Module Ks' (Fin n' → LL')] [IsScalarTower Ks' LL' (Fin n' → LL')]
    {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
    {W' : (LL' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
    {G0 G0' : Type} [Group G0] [Fintype G0] [Group G0'] [Fintype G0']
    (A : FormsL LL Ks (Fin n → LL) W G0) (A' : FormsL LL' Ks' (Fin n' → LL') W' G0') (φ : LL →+* LL') (e : G0 ≃* G0')
    (J0 : Subgroup G0) (lam0 : J0 →* LLˣ) (eC : G0 → LL) (J0' : Subgroup G0') (lam0' : J0' →* LL'ˣ) (eC' : G0' → LL')
    (hρ : ∀ g (x : Fin n → LL) (x' : Fin n' → LL'), (∀ (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → x' k' = φ (x k)) →
      ∀ (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → A'.ρ (e g) x' k' = φ (A.ρ g x k))
    (hchi : ∀ g, ((A'.chi (e g) : LL'ˣ) : LL') = φ (A.chi g))
    (hJ : ∀ g, e g ∈ J0' ↔ g ∈ J0)
    (hlam : ∀ g (hg : g ∈ J0) (hg' : e g ∈ J0'), ((lam0' ⟨e g, hg'⟩ : LL'ˣ) : LL') = φ (lam0 ⟨g, hg⟩))
    (heC : ∀ g, eC' (e g) = φ (eC g)) :
    A'.Wgood J0' lam0' eC' = Submodule.span LL' {x' | ∃ x ∈ A.Wgood J0 lam0 eC,
      ∀ (k : Fin n) (k' : Fin n'), (k : ℕ) = k' → x' k' = φ (x k)} := by
  subst hn
  have hS : {x' : Fin n → LL' | ∃ x ∈ A.Wgood J0 lam0 eC, ∀ (k k' : Fin n), (k : ℕ) = k' → x' k' = φ (x k)} =
      cw φ '' (A.Wgood J0 lam0 eC : Set (Fin n → LL)) := by
    ext x'
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, funext fun k => (h k k rfl).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, fun k k' hk => by rw [Fin.ext hk]; rfl⟩
  rw [hS]
  refine wgood_bc A A' φ e J0 lam0 eC J0' lam0' eC' (fun g x => ?_) hchi hJ hlam heC
  funext k
  exact hρ g x (cw φ x) (fun k k' hk => by rw [Fin.ext hk]; rfl) k k rfl
end GlobalTheory.Mem.R3.GoodBC
