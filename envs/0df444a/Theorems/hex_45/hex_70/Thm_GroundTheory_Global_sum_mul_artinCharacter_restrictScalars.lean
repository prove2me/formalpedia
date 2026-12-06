-- Prove2me | Theorems.hex_45.hex_70.Thm_GroundTheory_Global_sum_mul_artinCharacter_restrictScalars
-- name    : GroundTheory.Global.sum_mul_artinCharacter_restrictScalars
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:12.710541+00:00
-- url     : https://prove2.me/theorems/4570dedb-7885-5ed5-8940-6a08fff6721c
-- title:
--   Global: sum mul artin Character restrict Scalars
-- statement:
--   The Global construction uses the sum mul artin Character restrict Scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L75-L88

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  [ValuativeExtension K F] [ValuativeExtension F L] [ValuativeExtension K L]
  [FiniteDimensional K F] [FiniteDimensional F L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.Global.sum_mul_artinCharacter_restrictScalars (ψ : (L ≃ₐ[F] L) → ℂ) :
    ∑ h : L ≃ₐ[F] L, ψ h * (artinCharacter K L (h.restrictScalars K) : ℂ) =
      Nat.card (L ≃ₐ[F] L) * (residueDegree K F * charArtinConductor F L ψ +
        ((residueDegree K F * differentExponent K F : ℕ) : ℂ) * ψ 1) := by sorry
