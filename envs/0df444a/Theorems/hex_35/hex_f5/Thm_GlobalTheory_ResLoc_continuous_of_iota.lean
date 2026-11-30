-- Prove2me | Theorems.hex_35.hex_f5.Thm_GlobalTheory_ResLoc_continuous_of_iota
-- name    : GlobalTheory.ResLoc.continuous_of_iota
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:26.468496+00:00
-- url     : https://prove2.me/theorems/35f58c4b-e081-5d07-a764-7bcae578fd94
-- title:
--   Res Loc: continuous of iota
-- statement:
--   The Res Loc construction uses the continuous of iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfIota.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfIota.lean#L110-L122

import Mathlib
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Definitions.hex_28.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOneOfCompact
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResLoc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.LocalInv
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts GlobalTheory.ParamRep
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.ResLoc.continuous_of_iota (i : N.Loc) {Y : Type} [TopologicalSpace Y] (u : Y → N.O i)
    (hd : Continuous fun y => iotaOQ N A i (u y)) : Continuous u := by sorry
