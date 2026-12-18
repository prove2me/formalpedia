-- Prove2me | Theorems.hex_17.hex_25.Thm_GlobalTheory_Mem_R3_GoodBC_wgood_bc
-- name    : GlobalTheory.Mem.R3.GoodBC.wgood_bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:07:47.950025+00:00
-- url     : https://prove2.me/theorems/1725692d-7c83-55f1-b694-5fd622c74e88
-- title:
--   Good BC: wgood bc
-- statement:
--   The Good BC construction uses the wgood bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanCw.lean#L156-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanCw.lean#L156-L207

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

theorem GlobalTheory.Mem.R3.GoodBC.wgood_bc {LL LL' Ks Ks' : Type} [Field LL] [NumberField LL] [Field LL'] [NumberField LL'] [Field Ks] [NumberField Ks]
    [Field Ks'] [NumberField Ks'] [Algebra Ks LL] [Algebra Ks' LL'] {n : ℕ}
    [Module Ks (Fin n → LL)] [IsScalarTower Ks LL (Fin n → LL)] [Module Ks' (Fin n → LL')] [IsScalarTower Ks' LL' (Fin n → LL')]
    {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
    {W' : (LL' →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)]
    {G0 G0' : Type} [Group G0] [Fintype G0] [Group G0'] [Fintype G0']
    (A : FormsL LL Ks (Fin n → LL) W G0) (A' : FormsL LL' Ks' (Fin n → LL') W' G0') (φ : LL →+* LL') (e : G0 ≃* G0')
    (J0 : Subgroup G0) (lam0 : J0 →* LLˣ) (eC : G0 → LL) (J0' : Subgroup G0') (lam0' : J0' →* LL'ˣ) (eC' : G0' → LL')
    (hρ : ∀ g x, A'.ρ (e g) (cw φ x) = cw φ (A.ρ g x))
    (hchi : ∀ g, ((A'.chi (e g) : LL'ˣ) : LL') = φ (A.chi g))
    (hJ : ∀ g, e g ∈ J0' ↔ g ∈ J0)
    (hlam : ∀ g (hg : g ∈ J0) (hg' : e g ∈ J0'), ((lam0' ⟨e g, hg'⟩ : LL'ˣ) : LL') = φ (lam0 ⟨g, hg⟩))
    (heC : ∀ g, eC' (e g) = φ (eC g)) :
    A'.Wgood J0' lam0' eC' = Submodule.span LL' (cw φ '' (A.Wgood J0 lam0 eC : Set (Fin n → LL))) := by sorry
