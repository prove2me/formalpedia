-- Prove2me | Theorems.hex_34.hex_c1.Thm_GlobalTheory_Mem_RayZeta_isFrob_restrictNormal
-- name    : GlobalTheory.Mem.RayZeta.isFrob_restrictNormal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:12:46.272923+00:00
-- url     : https://prove2.me/theorems/34c1a7df-6bd5-5aab-b5d9-79e221e0a098
-- title:
--   Ray Zeta: is Frob restrict Normal
-- statement:
--   The Ray Zeta construction uses the is Frob restrict Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootsOfUnityMemRayClassFieldOfMultiple.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootsOfUnityMemRayClassFieldOfMultiple.lean#L18-L26

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_89.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultiple
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_RayMaximal_isFrob_restrictNormal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayZeta
variable {K M L : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L]
  [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
omit [NumberField M] [NumberField L]

theorem GlobalTheory.Mem.RayZeta.isFrob_restrictNormal [Normal K M] {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L} (h : GlobalTheory.NT.IsFrob L v σ) :
    GlobalTheory.NT.IsFrob M v (σ.restrictNormal M) := by sorry
