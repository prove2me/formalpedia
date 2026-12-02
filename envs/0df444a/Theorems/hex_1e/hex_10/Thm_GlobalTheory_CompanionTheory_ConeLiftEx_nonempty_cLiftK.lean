-- Prove2me | Theorems.hex_1e.hex_10.Thm_GlobalTheory_CompanionTheory_ConeLiftEx_nonempty_cLiftK
-- name    : GlobalTheory.CompanionTheory.ConeLiftEx.nonempty_cLiftK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:46.023276+00:00
-- url     : https://prove2.me/theorems/1e10674e-2409-5759-b853-1d022e2431f5
-- title:
--   Cone Lift Ex: nonempty c Lift K
-- statement:
--   The Cone Lift Ex construction uses the nonempty c Lift K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConeLift.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsConeLift.lean#L20-L46

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_13.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickJIsNilpotent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLiftEx

theorem GlobalTheory.CompanionTheory.ConeLiftEx.nonempty_cLiftK : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (D : E.LineData X) (s : ℕ), Nonempty (CLiftK (KS q s (𝒱D D)).ι D) := by sorry
