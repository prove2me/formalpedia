-- Prove2me | Theorems.hex_23.hex_aa.Thm_PI_AmpRootHaarW_lm_eq
-- name    : PI.AmpRootHaarW.lm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:31.992423+00:00
-- url     : https://prove2.me/theorems/23aa3c54-c6c0-57de-b0a7-837e3f72288f
-- title:
--   Amp Root Haar W: lm eq
-- statement:
--   The Amp Root Haar W construction uses the lm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L93-L98

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.lm_eq (p : Point ℂ (r + 1)) (s' v : rootPat p → ℂ) (q : rootPat p) :
    ((1 + vM (rootPat p) s') * (1 + vM (rootPat p) v)) q.1.1 q.1.2 = v q + gS p s' q v := by sorry
