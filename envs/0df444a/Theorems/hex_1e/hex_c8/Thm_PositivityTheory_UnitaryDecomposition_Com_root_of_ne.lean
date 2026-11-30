-- Prove2me | Theorems.hex_1e.hex_c8.Thm_PositivityTheory_UnitaryDecomposition_Com_root_of_ne
-- name    : PositivityTheory.UnitaryDecomposition.Com.root_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:58.593079+00:00
-- url     : https://prove2.me/theorems/1ec85192-42a6-57e3-996e-7742dc757663
-- title:
--   Com: root of ne
-- statement:
--   The Com construction uses the root of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/RootOfNe.lean#L23-L28

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}

theorem PositivityTheory.UnitaryDecomposition.Com.root_of_ne (hE : GlRel E) (hq : ∀ u v, qdet E u v = (∏ j, (u + m j)) • v) {Y : Fin (N + 1) → V} {κ : ℂ}
    (hY : EE E Y = κ • Y) (h0 : Y ≠ 0) : ∃ i, κ = N + m i := by sorry
