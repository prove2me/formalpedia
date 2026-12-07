-- Prove2me | Theorems.hex_31.hex_3b.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_blkDm_eq
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocAH.blkDm_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:22:47.221922+00:00
-- url     : https://prove2.me/theorems/313bde3b-b894-56a7-acb7-5c919e92635c
-- title:
--   Gen Fin Loc AH: blk Dm eq
-- statement:
--   The Gen Fin Loc AH construction uses the blk Dm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocA.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocA.lean#L22-L22

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_37.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocAH.blkDm_eq (M : Matrix (Fin (n + n)) (Fin (n + n)) R) : blkDm M = (bf M).toBlocks₂₂ := by sorry
