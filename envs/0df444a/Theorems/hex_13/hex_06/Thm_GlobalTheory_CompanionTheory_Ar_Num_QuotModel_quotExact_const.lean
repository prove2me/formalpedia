-- Prove2me | Theorems.hex_13.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_quotExact_const
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotExact_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:26.402161+00:00
-- url     : https://prove2.me/theorems/13065f16-896c-584b-a9a1-8e0266073e27
-- title:
--   Quot Model: quot Exact const
-- statement:
--   The Quot Model construction uses the quot Exact const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L340-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L340-L347

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.quotExact_const {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (x : (Σ k, ι k) → Ω) (ϖ : o) :
    QuotExact o x (lineFam o x (algebraMap o Ω ϖ * 1) 0)
      (lineFam o x (algebraMap o Ω ϖ * (algebraMap o Ω ϖ * 1)) 0) (lineFam o x 1 0)
      (lineFam o x (algebraMap o Ω ϖ * (algebraMap o Ω ϖ * 1)) 0) (lineFam o x 1 0)
      (lineFam o x (algebraMap o Ω ϖ * 1) 0) := by sorry
