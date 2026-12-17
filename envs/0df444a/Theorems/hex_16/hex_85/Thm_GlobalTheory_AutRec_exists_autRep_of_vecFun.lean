-- Prove2me | Theorems.hex_16.hex_85.Thm_GlobalTheory_AutRec_exists_autRep_of_vecFun
-- name    : GlobalTheory.AutRec.exists_autRep_of_vecFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:14.865698+00:00
-- url     : https://prove2.me/theorems/16850972-0396-52b0-aca1-1084f131e11d
-- title:
--   Aut Rec: exists aut Rep of vec Fun
-- statement:
--   The Aut Rec construction uses the exists aut Rep of vec Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutRepOfVecFun.lean#L31-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutRepOfVecFun.lean#L31-L109

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuousStatement
import Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairingStatement
import Definitions.hex_5b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleInvariantPairingStatement
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanRhoKInfU
import Definitions.hex_4d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepWeightEmbeddingStatement
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_20.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutRepOfVecFun
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutRec

theorem GlobalTheory.AutRec.exists_autRep_of_vecFun : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (B : autU E n →ₗ⋆[ℂ] autU E n →ₗ[ℂ] ℂ), (∀ u v, star (B u v) = B v u) → (∀ v, 0 ≤ (B v v).re) → (∀ v, B v v = 0 → v = 0) → (∀ g u v, B (autRep E n g u) (autRep E n g v) = B u v) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (σ : ι → (E →+* ℂ)) (mu : ι → ℕ → ℕ) (sh : ι → ℤ), Function.Injective (fun τ => InfinitePlace.mk (σ τ)) → (∀ τ, Antitone (Formalism.CohomologicalDescent.LD.res n (mu τ))) → ∀ F : UA E n → NablaT ℂ n mu, F ≠ 0 → (∀ y ∈ infU E n, ∀ g, F (g * y) = F g) → (∀ γ ∈ ratU E n, ∀ g, F (γ * g) = wtOp ℂ n mu sh (fun τ => cEmb (σ τ) γ) (F g)) → (∀ᶠ y in 𝓝 (1 : UA E n), ∀ g, F (g * y) = F g) → ∃ π, IsAutRepU π ∧ (∀ τ, ∃ lam : DomWeight n, (∀ a, lam.w a = (mu τ a : ℤ) + sh τ) ∧ HasWeightAt π (σ τ) lam ∧ HasWeightAt π (ComplexEmbedding.conjugate (σ τ)) lam.dual) ∧ ∃ φ ∈ π, φ ≠ 0 ∧ ∀ (κ : Type) (R : Finset κ) (s : κ → UA E n) (c : ℂ), (∀ i ∈ R, s i ∈ finU E n) → (∀ g, ∑ i ∈ R, F (g * s i) = c • F g) → ∑ i ∈ R, RU E n (s i) φ = c • φ := by sorry
