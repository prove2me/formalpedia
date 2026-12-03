-- Prove2me | Theorems.hex_13.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_constant_bound
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_constant_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:14.728546+00:00
-- url     : https://prove2.me/theorems/13ab5a7f-be1a-5c46-a108-6e40b2418cf2
-- title:
--   Trace Integrality: branching constant bound
-- statement:
--   The Trace Integrality construction uses the branching constant bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L72-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingLinkFamilyNormalised.lean#L72-L113

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_constant_bound (n : ℕ) (lt : DomWeight (n + 1)) (sg : DomWeight n) (hI : Interlace lt sg) :
    (((Formalism.BranchingDeterminantCap.cCap lt.w sg.w : ℤ) : ℝ) ^ 2) * dimV lt.w ≤
      Real.exp (2 * n * Real.log (lt.spread : ℝ) * (∑ i : Fin n, (min (lenP lt i) (baseWeightDifference lt sg) : ℝ)) +
        Real.log (dimV lt.w)) := by sorry
