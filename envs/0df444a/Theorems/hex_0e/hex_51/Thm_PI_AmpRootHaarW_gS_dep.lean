-- Prove2me | Theorems.hex_0e.hex_51.Thm_PI_AmpRootHaarW_gS_dep
-- name    : PI.AmpRootHaarW.gS_dep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:14.282266+00:00
-- url     : https://prove2.me/theorems/0e510f42-8ede-518e-a8a8-fc2bc50eb4a5
-- title:
--   Amp Root Haar W: g S dep
-- statement:
--   The Amp Root Haar W construction uses the g S dep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L100-L116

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

theorem PI.AmpRootHaarW.gS_dep (p : Point ℂ (r + 1)) (s' : rootPat p → ℂ) (q : rootPat p) (v w : rootPat p → ℂ)
    (h : ∀ q', rk (rootPat p) q' < rk (rootPat p) q → v q' = w q') : gS p s' q v = gS p s' q w := by sorry
