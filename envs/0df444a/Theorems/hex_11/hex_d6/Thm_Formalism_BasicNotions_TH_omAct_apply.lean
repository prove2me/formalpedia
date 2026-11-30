-- Prove2me | Theorems.hex_11.hex_d6.Thm_Formalism_BasicNotions_TH_omAct_apply
-- name    : Formalism.BasicNotions.TH.omAct_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:17:09.793419+00:00
-- url     : https://prove2.me/theorems/11d677ff-8055-553a-9aa0-2f50ca371ba9
-- title:
--   TH: om Act apply
-- statement:
--   The TH construction uses the om Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTheta.lean#L231-L233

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
open MvPolynomial

theorem Formalism.BasicNotions.TH.omAct_apply {p q r s : ℕ} (Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) :
    omAct p q r s Z = ∑ l, ∑ l', Z l l' • omE l l' := by sorry
