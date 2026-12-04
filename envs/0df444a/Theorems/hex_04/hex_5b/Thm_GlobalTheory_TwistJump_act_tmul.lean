-- Prove2me | Theorems.hex_04.hex_5b.Thm_GlobalTheory_TwistJump_act_tmul
-- name    : GlobalTheory.TwistJump.act_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:31:34.401154+00:00
-- url     : https://prove2.me/theorems/045bce4b-0efc-5a38-9700-fc31ce4232b4
-- title:
--   Twist Jump: act tmul
-- statement:
--   The Twist Jump construction uses the act tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LineOfSingleJump.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LineOfSingleJump.lean#L35-L38

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistJump
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {Qp BdR LL A : Type} [Field Qp] [CommRing BdR] [Algebra Qp BdR] [Field LL] [Algebra Qp LL]
  [CommRing A] [Algebra Qp A] [Algebra LL A] [IsScalarTower Qp LL A]
  (V : Type) [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable {V}

theorem GlobalTheory.TwistJump.act_tmul (ε : A →ₐ[LL] LL) (a : A) (b : BdR) (y : V ⊗[Qp] BdR) :
    act V ε (a ⊗ₜ b) y =
      ε a • AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V) (LinearMap.mulLeft Qp b) y := by sorry
