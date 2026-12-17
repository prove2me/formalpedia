-- Prove2me | Theorems.hex_16.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCF_Rg_finite_of_cusp_of_constTerm_72f9edef4a58
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCF_Rg_finite_of_cusp_of_constTerm_72f9edef4a58
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:16:44.420865+00:00
-- url     : https://prove2.me/theorems/16112862-3d04-5c87-92b4-52fcdbfdd485
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCF Rg finite of cusp of const Term 72f9edef4a58: P2 M Global Theory Companion Theory Hypotheses  HCF Rg finite of cusp of const Term 72f9edef4a58
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCF Rg finite of cusp of const Term 72f9edef4a58 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCF Rg finite of cusp of const Term 72f9edef4a58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteOfCuspOfConstTerm.lean#L61-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteOfCuspOfConstTerm.lean#L61-L121

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_eb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstTermEqZeroOfFrame
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_36.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IteratedDerivOneP
import Definitions.hex_71.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FormsSubsetFormsOnEmpty
import Definitions.hex_dd.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteOfCuspOfConstTerm
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCF GlobalTheory.CompanionTheory.Hypotheses₂.HCF.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCF_Rg_finite_of_cusp_of_constTerm_72f9edef4a58 {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (V : HSp D) (U : Subgroup (GA D V)) (ε : D.what₂.Tau → Fin V.rank → Bool)
    (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (W : D.what₂.Tau → Type)
    [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)] (ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ))
    (c : D.what₂.Tau → ℕ → ℂ)
    (hcusp : FiniteDimensional ℂ (Submodule.span ℂ {φ | φ ∈ forms θ V U ε fr ρ c ∧ IsCuspFun V φ}))
    (hct : ∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (hC : IsIsoFrame V C),
      FiniteDimensional ℂ (Submodule.span ℂ
        (GlobalTheory.Cusp.constTerm (GlobalTheory.Cusp.frameFlag hC) '' forms θ V U ε fr ρ c))) :
    FiniteDimensional ℂ (Submodule.span ℂ (forms θ V U ε fr ρ c)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCF».«Rg».«finite_of_cusp_of_constTerm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCF_Rg_finite_of_cusp_of_constTerm_72f9edef4a58
