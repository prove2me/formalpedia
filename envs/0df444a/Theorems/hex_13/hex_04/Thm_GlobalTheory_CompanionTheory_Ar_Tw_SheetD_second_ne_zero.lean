-- Prove2me | Theorems.hex_13.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_second_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.SheetD.second_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:11.470008+00:00
-- url     : https://prove2.me/theorems/1304d014-0f42-48b5-ae0b-2ddec7fc70a0
-- title:
--   Sheet D: second ne zero
-- statement:
--   The Sheet D construction uses the second ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistHeightIntegralDecomposition.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistHeightIntegralDecomposition.lean#L56-L69

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_00.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.SheetD
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.Tw
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.SheetD.second_ne_zero {p : ℕ} (hp : p ≠ 0) {Q : Ideal (MRing ι)} {u : (Σ o, Tb ι o) → ℂ}
    (hu : u ∈ mcPts (twist p Q)) : u ⟨none, (1 : Fin 2)⟩ ≠ 0 := by sorry
