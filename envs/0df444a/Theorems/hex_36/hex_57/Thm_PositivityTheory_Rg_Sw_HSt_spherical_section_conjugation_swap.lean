-- Prove2me | Theorems.hex_36.hex_57.Thm_PositivityTheory_Rg_Sw_HSt_spherical_section_conjugation_swap
-- name    : PositivityTheory.Rg.Sw.HSt.spherical_section_conjugation_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:55.556363+00:00
-- url     : https://prove2.me/theorems/36575c75-e5d6-5856-8b9a-7f4cdb9d66c1
-- title:
--   HSt: spherical section conjugation swap
-- statement:
--   The HSt construction uses the spherical section conjugation swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionConjugationSwap.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionConjugationSwap.lean#L92-L94

import Mathlib
import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_1c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionConjugationSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.spherical_section_conjugation_swap (p q : ℕ) (e : ℤ) (y : GR n) : F0 p q e (cHom n y) = F0 q p e y := by sorry
