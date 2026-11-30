-- Prove2me | Theorems.hex_14.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Tw_eval_inc
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.eval_inc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:38:37.827413+00:00
-- url     : https://prove2.me/theorems/141eb5e5-f966-403c-8736-190e9f436dbf
-- title:
--   Tw: eval inc
-- statement:
--   The Tw construction uses the eval inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L190-L194

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.eval_inc (z : (Σ k, ι k) → ℂ) (v : Fin 2 → ℂ) (f : MRing ι) :
    eval (glue z v) (map (Int.castRingHom ℂ) (inc f)) = eval z (map (Int.castRingHom ℂ) f) := by sorry
