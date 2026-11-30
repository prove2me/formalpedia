-- Prove2me | Theorems.hex_33.hex_47.Thm_PositivityTheory_Rg_Sw_AbsSt_continuous_spherical_section
-- name    : PositivityTheory.Rg.Sw.AbsSt.continuous_spherical_section
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:13:26.605171+00:00
-- url     : https://prove2.me/theorems/334741f3-bfde-5925-b761-3c458b6cc28f
-- title:
--   Abs St: continuous spherical section
-- statement:
--   The Abs St construction uses the continuous spherical section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L45-L49

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem PositivityTheory.Rg.Sw.AbsSt.continuous_spherical_section (hD : CayleyBlocksInvertible) (n p q : ℕ) (e : ℤ) : Continuous (F0 p q e : GR n → ℂ) := by sorry
