-- Prove2me | Theorems.hex_22.hex_d1.Thm_GroundTheory_Global_artinCharacter_restrictScalars_tower
-- name    : GroundTheory.Global.artinCharacter_restrictScalars_tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:28:17.84593+00:00
-- url     : https://prove2.me/theorems/22d18c34-cb53-5755-bf8f-4c6dae8bf479
-- title:
--   Global: artin Character restrict Scalars tower
-- statement:
--   The Global construction uses the artin Character restrict Scalars tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L51-L73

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
open Classical

theorem GroundTheory.Global.artinCharacter_restrictScalars_tower (h : L ≃ₐ[F] L) :
    (artinCharacter K L (h.restrictScalars K) : ℂ) =
      residueDegree K F * artinCharacter F L h +
        if h = 1 then (Nat.card (L ≃ₐ[F] L) : ℂ) * (residueDegree K F * differentExponent K F : ℕ)
        else 0 := by sorry
