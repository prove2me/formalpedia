-- Prove2me | Theorems.hex_1a.hex_12.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_matL_apply
-- name    : PositivityTheory.Rg.Sw.Glob.SchDH.matL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:06:17.224492+00:00
-- url     : https://prove2.me/theorems/1a1289e4-d3f0-5908-92dc-ba515aabac31
-- title:
--   Sch DH: mat L apply
-- statement:
--   The Sch DH construction uses the mat L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/MatLApply.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/MatLApply.lean#L25-L26

import Definitions.hex_bf.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_NormIterFstComp
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_MatLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MvPolynomial Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.SchDH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.SchDH.matL_apply (M : Matrix (Fin m) (Fin m) ℂ) (y : Fin m → Fin n → ℂ) (a : Fin m) (i : Fin n) :
    matL M y a i = ∑ c, M a c * y c i := by sorry
