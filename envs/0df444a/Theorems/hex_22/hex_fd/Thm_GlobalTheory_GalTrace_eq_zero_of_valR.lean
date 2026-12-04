-- Prove2me | Theorems.hex_22.hex_fd.Thm_GlobalTheory_GalTrace_eq_zero_of_valR
-- name    : GlobalTheory.GalTrace.eq_zero_of_valR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:57.082922+00:00
-- url     : https://prove2.me/theorems/22fd086f-8182-5036-a409-6c81068090d2
-- title:
--   Gal Trace: eq zero of val R
-- statement:
--   The Gal Trace construction uses the eq zero of val R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L57-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgePullHodgeTraceHodgePull.lean#L57-L71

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

theorem GlobalTheory.GalTrace.eq_zero_of_valR {W : Scheme.{0}} (sW : W ⟶ Sp ℂ) [LocallyOfFiniteType sW] [IsReduced W]
    {V : W.Opens} (f : Γ(W, V))
    (h : ∀ x : Sp ℂ ⟶ W, x ≫ sW = 𝟙 _ → ⊤ ≤ x ⁻¹ᵁ V → valR x V f = 0) : f = 0 := by sorry
