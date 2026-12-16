-- Prove2me | Theorems.hex_3d.hex_09.Thm_GlobalTheory_ThetaRealAt_exists_fg_at
-- name    : GlobalTheory.ThetaRealAt.exists_fg_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:26:52.860598+00:00
-- url     : https://prove2.me/theorems/3d096025-9578-5ca9-86ce-be8ee7360504
-- title:
--   Theta Real At: exists fg at
-- statement:
--   The Theta Real At construction uses the exists fg at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSystemRealisationRegularAtPrime.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSystemRealisationRegularAtPrime.lean#L36-L68

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
open GlobalTheory GlobalTheory.ThetaRealAt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.ThetaRealAt.exists_fg_at (R : Subalgebra o Ω) (hR : R.FG) (𝔭 : Ideal R) [h𝔭 : 𝔭.IsPrime] (V : (Sp R).Opens)
    (hx : (show Sp R from (⟨𝔭, h𝔭⟩ : PrimeSpectrum R)) ∈ V) :
    ∃ (R' : Subalgebra o Ω) (h : R ≤ R'), R'.FG ∧ (∀ z ∈ R', ∃ a b : R, b ∉ 𝔭 ∧ z = (a : Ω) / (b : Ω)) ∧
      ∃ τ : Sp R' ⟶ V.toScheme, τ ≫ V.ι = spMap (Subalgebra.inclusion h).toRingHom := by sorry
