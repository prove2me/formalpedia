-- Prove2me | Theorems.hex_16.hex_dd.Thm_GlobalTheory_GalTrace_valR_secTrace
-- name    : GlobalTheory.GalTrace.valR_secTrace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:56:57.124976+00:00
-- url     : https://prove2.me/theorems/16dd6dbc-ee1f-5cef-9978-f6f6b6251466
-- title:
--   Gal Trace: val R sec Trace
-- statement:
--   The Gal Trace construction uses the val R sec Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L82-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L82-L112

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace

theorem GlobalTheory.GalTrace.valR_secTrace {k : Type} [CommRing k] {Z Y : Scheme.{0}} (s : Z ⟶ Sp k) (s' : Y ⟶ Sp k)
    (c : Y ⟶ Z) [IsFinite c] [Etale c] {U : Z.Opens} (hU : IsAffineOpen U) (z : Sp ℂ ⟶ Z)
    (hz : ⊤ ≤ z ⁻¹ᵁ U) {ι : Type} (R : Finset ι) (y : ι → (Sp ℂ ⟶ Y)) (hy : ∀ r, y r ≫ c = z)
    (hinj : Set.InjOn y R) (hsurj : ∀ t : Sp ℂ ⟶ Y, t ≫ c = z → ∃ r ∈ R, y r = t)
    (b : Sec s' (c ⁻¹ᵁ U)) :
    valR z U (secTrace s s' hU b) = ∑ r ∈ R, valR (y r) (c ⁻¹ᵁ U) b := by sorry
