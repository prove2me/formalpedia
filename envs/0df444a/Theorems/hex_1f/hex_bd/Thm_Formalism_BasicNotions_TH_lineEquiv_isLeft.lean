-- Prove2me | Theorems.hex_1f.hex_bd.Thm_Formalism_BasicNotions_TH_lineEquiv_isLeft
-- name    : Formalism.BasicNotions.TH.lineEquiv_isLeft
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:21:17.796424+00:00
-- url     : https://prove2.me/theorems/1fbde00c-3c01-445b-b8ce-f342a942f5ce
-- title:
--   TH: line Equiv is Left
-- statement:
--   The TH construction uses the line Equiv is Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L223-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L223-L225

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.TH
open Matrix MeasureTheory
attribute [instance] GKMod.acg GKMod.mod
attribute [instance] GrpData.grp GrpData.top GrpData.tgrp GrpData.ms GrpData.bs GrpData.isHaar
attribute [instance] URep.nacg URep.ips URep.cs

theorem Formalism.BasicNotions.TH.lineEquiv_isLeft {p q r s : ℕ} (l : Ln p q r s) :
    (lineEquiv p q r s l).isLeft = linePos l := by sorry
