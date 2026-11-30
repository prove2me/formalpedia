-- Prove2me | Theorems.hex_40.hex_18.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_conj_cell
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.conj_cell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:14:44.667678+00:00
-- url     : https://prove2.me/theorems/4018cea4-3d86-56b4-9407-63e8a58a7867
-- title:
--   DF: conj cell
-- statement:
--   The DF construction uses the conj cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/WeightFactorDilation.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/WeightFactorDilation.lean#L87-L97

import Mathlib
import Definitions.hex_7c.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
import Definitions.hex_9e.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_WeightFactorDilation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.DF.conj_cell {X : Fin n → ℝ} {a : ℝ → GR n} (ha : ∀ s, IsDil X s (a s)) (g : GR n)
    (b : Matrix (Fin n) (Fin n) ℂ) (hg : mR g = JJ n * nU b) (h : ℝ) :
    mR (a h * g * a h) = JJ n * nU (bS X h b) := by sorry
