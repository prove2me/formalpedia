-- Prove2me | Theorems.hex_32.hex_6d.Thm_PI_LocHerm_OProj_proj_of_idem
-- name    : PI.LocHerm.OProj.proj_of_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:54.015455+00:00
-- url     : https://prove2.me/theorems/326d489b-6b16-4899-82f3-7d676f0654d6
-- title:
--   OProj: proj of idem
-- statement:
--   The OProj construction uses the proj of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L60-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L60-L87

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {A R Q : Type*} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup Q] [Module R Q]
variable (A)

theorem PI.LocHerm.OProj.proj_of_idem [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite R Q] (e : R)
    (he : ∀ x : R, ∃ a : A, x * e = algebraMap A R a * e) (hQ : ∀ q : Q, e • q = q)
    (htf : ∀ (a : A) (q : Q), a ≠ 0 → algebraMap A R a • q = 0 → q = 0) :
    Module.Projective R Q := by sorry
