-- Prove2me | Theorems.hex_15.hex_d6.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_j_inj
-- name    : GlobalTheory.CompanionTheory.PolySes.sqMap_j_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:07.495354+00:00
-- url     : https://prove2.me/theorems/15d6faad-a83d-5125-be64-a6e802fd81d0
-- title:
--   Poly Ses: sq Map j inj
-- statement:
--   The Poly Ses construction uses the sq Map j inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L167-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L167-L178

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}

theorem GlobalTheory.CompanionTheory.PolySes.sqMap_j_inj (h₃ : Q.Crit b r) (a' : IdF Φ.A) (T : C) :
    Function.Injective (sqMap a' (b r) (Q.j T)) := by sorry
