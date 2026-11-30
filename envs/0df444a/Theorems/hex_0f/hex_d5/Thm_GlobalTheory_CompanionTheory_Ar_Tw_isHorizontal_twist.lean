-- Prove2me | Theorems.hex_0f.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Tw_isHorizontal_twist
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.isHorizontal_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:11.230949+00:00
-- url     : https://prove2.me/theorems/0fd52db3-658c-4c57-a037-f35107e0b342
-- title:
--   Tw: is Horizontal twist
-- statement:
--   The Tw construction uses the is Horizontal twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsHorizontalTwist.lean#L286-L292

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

theorem GlobalTheory.CompanionTheory.Ar.Tw.isHorizontal_twist (p : ℕ) {W : Ideal (MRing ι)} (hW : IsHorizontal W) :
    IsHorizontal (twist p W) := by sorry
