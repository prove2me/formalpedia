-- Prove2me | Theorems.hex_22.hex_c4.Thm_GlobalTheory_CompanionTheory_TwUnfold_map_repR
-- name    : GlobalTheory.CompanionTheory.TwUnfold.map_repR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:19:36.487588+00:00
-- url     : https://prove2.me/theorems/22c4c17f-cfab-5f2b-8e37-4c4f485e61ad
-- title:
--   Tw Unfold: map rep R
-- statement:
--   The Tw Unfold construction uses the map rep R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L42-L43

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]

theorem GlobalTheory.CompanionTheory.TwUnfold.map_repR (ι : R →* G) {S : Subgroup ι.range} (q : ι.range ⧸ S) : ι (repR ι q) = (q.out : G) := by sorry
