-- Prove2me | Theorems.hex_1f.hex_11.Thm_GroundTheory_LocalField_addVal_discr_eq_sum_irrChars_nat
-- name    : GroundTheory.LocalField.addVal_discr_eq_sum_irrChars_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:09:11.464392+00:00
-- url     : https://prove2.me/theorems/1f11f863-dcfd-5b2e-889f-dedbf665f514
-- title:
--   Local Field: add Val discr eq sum irr Chars nat
-- statement:
--   The Local Field construction uses the add Val discr eq sum irr Chars nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L206-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorBrauer.lean#L206-L226

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]

theorem GroundTheory.LocalField.addVal_discr_eq_sum_irrChars_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    ∃ f d : ((L ≃ₐ[K] L) → ℂ) → ℕ, (∀ χ ∈ irrChars (L ≃ₐ[K] L),
      charArtinConductor K L χ = f χ ∧ χ 1 = d χ) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) =
        ((∑ χ ∈ irrChars (L ≃ₐ[K] L), d χ * f χ : ℕ) : ℕ∞) := by sorry
