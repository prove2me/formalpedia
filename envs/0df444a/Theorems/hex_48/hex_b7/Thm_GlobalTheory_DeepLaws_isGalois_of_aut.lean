-- Prove2me | Theorems.hex_48.hex_b7.Thm_GlobalTheory_DeepLaws_isGalois_of_aut
-- name    : GlobalTheory.DeepLaws.isGalois_of_aut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:05:18.122778+00:00
-- url     : https://prove2.me/theorems/48b7d149-55cb-51db-8c95-0e2ee44be54a
-- title:
--   Deep Laws: is Galois of aut
-- statement:
--   The Deep Laws construction uses the is Galois of aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepLevelCoverPrincipalLevelLawsGalois.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepLevelCoverPrincipalLevelLawsGalois.lean#L17-L44

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CovTop GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open GlobalTheory GlobalTheory.DeepLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.DeepLaws.isGalois_of_aut (K L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (j : K →+* L)
    (hj : ∀ a : K, ((j a : L) : ℂ) = a)
    (hs : ∀ s : ℂ ≃+* ℂ, (∀ a ∈ K, s a = a) → ∀ a ∈ L, s a ∈ L) :
    letI : Algebra K L := j.toAlgebra
    IsGalois K L := by sorry
