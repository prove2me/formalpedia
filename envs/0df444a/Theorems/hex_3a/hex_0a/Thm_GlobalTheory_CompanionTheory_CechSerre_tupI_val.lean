-- Prove2me | Theorems.hex_3a.hex_0a.Thm_GlobalTheory_CompanionTheory_CechSerre_tupI_val
-- name    : GlobalTheory.CompanionTheory.CechSerre.tupI_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:06:53.481865+00:00
-- url     : https://prove2.me/theorems/3a0a5431-67e5-5942-a7f5-a450b2b82556
-- title:
--   Cech Serre: tup I val
-- statement:
--   The Cech Serre construction uses the tup I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L238-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L238-L240

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type}
  (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) {p q : ℕ}

theorem GlobalTheory.CompanionTheory.CechSerre.tupI_val (s : ComposableArrows (CH.cech (idxπ U hU) p).Elements q) (k : Fin (q + 1)) (a : Fin (p + 1)) :
    tupI U hU s a = ((s.obj k).2.1 a).1 := by sorry
