-- Prove2me | Theorems.hex_2d.hex_3e.Thm_P2M_GlobalTheory_Div_FramePull_grp__e0240ca41cc6
-- name    : P2M_GlobalTheory_Div_FramePull_grp__e0240ca41cc6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:27.232665+00:00
-- url     : https://prove2.me/theorems/2d3e713d-7726-57cf-8447-5ed681e0ccaa
-- title:
--   P2 M Global Theory Div Frame Pull grp  e0240ca41cc6: P2 M Global Theory Div Frame Pull grp  e0240ca41cc6
-- statement:
--   The P2 M Global Theory Div Frame Pull grp  e0240ca41cc6 construction uses the P2 M Global Theory Div Frame Pull grp  e0240ca41cc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFramesOfPullbackPowerOnNonzeroLocus.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFramesOfPullbackPowerOnNonzeroLocus.lean#L57-L59

import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_6b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesOfPullbackPowerOnNonzeroLocus
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
noncomputable section
open GlobalTheory GlobalTheory.Div GlobalTheory.Div.FramePull
variable {X X₀ : Scheme.{0}}

theorem P2M_GlobalTheory_Div_FramePull_grp__e0240ca41cc6 {M : Type} [CommGroup M] (S Γ W : M) (k : ℕ) :
    S ^ k * ((1 : M) ^ (k : ℤ) * Γ⁻¹ * W)⁻¹ = Γ * (S ^ k * W⁻¹) := by sorry

alias «GlobalTheory».«Div».«FramePull».«grp₂» := P2M_GlobalTheory_Div_FramePull_grp__e0240ca41cc6
