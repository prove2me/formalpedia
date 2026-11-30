-- Prove2me | Theorems.hex_06.hex_8c.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_exists_pts
-- name    : PositivityTheory.Rg.Sw.AbsSt.BasisPf.exists_pts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:13:40.27051+00:00
-- url     : https://prove2.me/theorems/068c8ef0-5259-5f01-b5cd-85a578480751
-- title:
--   Basis Pf: exists pts
-- statement:
--   The Basis Pf construction uses the exists pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BasisA.lean#L104-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BasisA.lean#L104-L137

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.BasisPf.exists_pts {X : Type*} : ∀ (N : ℕ) (f : Fin N → X → ℂ), LinearIndependent ℂ f →
    ∃ x : Fin N → X, (Matrix.of fun j l => f j (x l)).det ≠ 0 := by sorry
