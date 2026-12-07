-- Prove2me | Theorems.hex_43.hex_b4.Thm_period_ring_base_DualB_qB_eq
-- name    : period_ring_base.DualB.qB_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:13.85962+00:00
-- url     : https://prove2.me/theorems/43b48793-b872-50b8-8711-91c9638033e8
-- title:
--   Dual B: q B eq
-- statement:
--   The Dual B construction uses the q B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/TieQB.lean#L12-L18

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_f2.hex_97.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_TieQB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base period_ring_base.DualB
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]

theorem period_ring_base.DualB.qB_eq (q : ℚ_[l]) : PositivityTheory.LocInh.qB l q = period_ring_base.qB l q := by sorry
