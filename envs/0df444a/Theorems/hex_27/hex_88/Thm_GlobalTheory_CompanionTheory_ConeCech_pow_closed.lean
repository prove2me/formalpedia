-- Prove2me | Theorems.hex_27.hex_88.Thm_GlobalTheory_CompanionTheory_ConeCech_pow_closed
-- name    : GlobalTheory.CompanionTheory.ConeCech.pow_closed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:55.391807+00:00
-- url     : https://prove2.me/theorems/27884a6c-a33c-5700-b8bf-7e536deace52
-- title:
--   Cone Cech: pow closed
-- statement:
--   The Cone Cech construction uses the pow closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean#L64-L70

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.ConeCech.pow_closed (z : Co A 2) (hz : CH.d _ 2 z = 0) (k : ℕ) : CH.d _ (2 * k) (cupPowC A z k) = 0 := by sorry
