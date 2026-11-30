-- Prove2me | Theorems.hex_2f.hex_9f.Thm_GlobalTheory_CompanionTheory_QuotStageInt_exists_open_cover
-- name    : GlobalTheory.CompanionTheory.QuotStageInt.exists_open_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:03.116146+00:00
-- url     : https://prove2.me/theorems/2f9fcd41-1337-5518-9896-38ff9180cbbe
-- title:
--   Quot Stage Int: exists open cover
-- statement:
--   The Quot Stage Int construction uses the exists open cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L18-L33

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

theorem GlobalTheory.CompanionTheory.QuotStageInt.exists_open_cover :
    ∃ (U K : ℕ → Set G), (∀ i, IsOpen (U i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, U i ⊆ K i) ∧
      ∀ g, ∃ i, g ∈ U i := by sorry
