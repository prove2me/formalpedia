-- Prove2me | Theorems.hex_41.hex_53.Thm_P2M_GlobalTheory_PolStabInfW_polStab__42962204039a
-- name    : P2M_GlobalTheory_PolStabInfW_polStab__42962204039a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:11:47.707365+00:00
-- url     : https://prove2.me/theorems/41530af1-3141-5f98-aee3-96c7ea4c31d7
-- title:
--   P2 M Global Theory Pol Stab Inf W pol Stab  42962204039a: P2 M Global Theory Pol Stab Inf W pol Stab  42962204039a
-- statement:
--   The P2 M Global Theory Pol Stab Inf W pol Stab  42962204039a construction uses the P2 M Global Theory Pol Stab Inf W pol Stab  42962204039a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaPolynomialLinesInvariance.lean#L40-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaPolynomialLinesInvariance.lean#L40-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUpdate
import Definitions.hex_8c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivariance
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperators
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_23.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrintsStatement
import Definitions.hex_85.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecondStatement
import Definitions.hex_88.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExistsStatement
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPolynomialLinesInvariance
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolStabInfW
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.PolStabInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open scoped Classical

theorem P2M_GlobalTheory_PolStabInfW_polStab__42962204039a : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a')
    (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W),
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' →
    (∀ γ ∈ Lines σ G.V', ∀ f ∈ G.M'.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a' × Fin (a + a')),
      ActsD (evI F) (fun t => om' (γ (Multiplicative.ofAdd t), 1)) f f₁ → f₁ ∈ G.M'.Pol B.ψ B.emb) ∧
    (∀ k ∈ KInf σ G.V' B.emb, ∀ f ∈ G.M'.Pol B.ψ B.emb, ∀ f₁ : SInf F (Fin a' × Fin (a + a')),
      Acts (evI F) (om' (k, 1)) f f₁ → f₁ ∈ G.M'.Pol B.ψ B.emb) ∧
    (∀ γ ∈ Lines σ G.W, ∀ f ∈ G.M'.Pol B.ψ B.emb, ∃ f₁ ∈ G.M'.Pol B.ψ B.emb,
      ActsD (evI F) (fun t => om' (1, γ (Multiplicative.ofAdd t))) f f₁ ∧ ∀ f₂ : SInf F (Fin a' × Fin (a + a')),
        ActsD (evI F) (fun t => om' (1, γ (Multiplicative.ofAdd t))) f f₂ → f₂ = f₁) ∧
    (∀ k ∈ KInf σ G.W B.emb, ∀ f ∈ G.M'.Pol B.ψ B.emb, ∃ f₁ ∈ G.M'.Pol B.ψ B.emb,
      Acts (evI F) (om' (1, k)) f f₁ ∧ ∀ f₂ : SInf F (Fin a' × Fin (a + a')), Acts (evI F) (om' (1, k)) f f₂ → f₂ = f₁) := by sorry

alias «GlobalTheory».«PolStabInfW».«polStab'» := P2M_GlobalTheory_PolStabInfW_polStab__42962204039a
