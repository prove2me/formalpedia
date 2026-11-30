-- Prove2me | Theorems.hex_48.hex_41.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restTwoSums_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.restTwoSums_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:26:20.983439+00:00
-- url     : https://prove2.me/theorems/4841d28b-4510-5080-9e3f-8c9a77cd2940
-- title:
--   Pf: rest Two Sums of
-- statement:
--   The Pf construction uses the rest Two Sums of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L205-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L205-L360

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.restTwoSums_of (hT1 : MuAltH p) (hT2 : DualH p)
    (hF : ∀ (n' r0 r1 : ℕ) (K' : Type) [Field K'] (R : Subring K'), FrobSumH p n' r0 r1 K' R) (hW : FrobWH p) :
    TwoSumsCondition p := by sorry
