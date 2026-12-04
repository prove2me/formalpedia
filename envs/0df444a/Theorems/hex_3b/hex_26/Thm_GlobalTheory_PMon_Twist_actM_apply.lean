-- Prove2me | Theorems.hex_3b.hex_26.Thm_GlobalTheory_PMon_Twist_actM_apply
-- name    : GlobalTheory.PMon.Twist.actM_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:51.029626+00:00
-- url     : https://prove2.me/theorems/3b2686ec-2764-58ce-8e08-62e7d051d347
-- title:
--   Twist: act M apply
-- statement:
--   The Twist construction uses the act M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasHodgeTateWeightFrameCharacterTwist.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasHodgeTateWeightFrameCharacterTwist.lean#L18-L18

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasHodgeTateWeightFrameCharacterTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)

theorem GlobalTheory.PMon.Twist.actM_apply (g : GQ l) (b : P.R.BdR) : actM P g b = P.actQdR g b := by sorry
