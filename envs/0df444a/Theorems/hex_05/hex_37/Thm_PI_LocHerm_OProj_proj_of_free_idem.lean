-- Prove2me | Theorems.hex_05.hex_37.Thm_PI_LocHerm_OProj_proj_of_free_idem
-- name    : PI.LocHerm.OProj.proj_of_free_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:00:16.174239+00:00
-- url     : https://prove2.me/theorems/053715c7-32ca-4ed9-94c5-8f8502ab44db
-- title:
--   OProj: proj of free idem
-- statement:
--   The OProj construction uses the proj of free idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L15-L56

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

theorem PI.LocHerm.OProj.proj_of_free_idem [Module A Q] [IsScalarTower A R Q] [Module.Free A Q] (e : R)
    (he : ∀ x : R, ∃ a : A, x * e = algebraMap A R a * e) (hQ : ∀ q : Q, e • q = q) :
    Module.Projective R Q := by sorry
