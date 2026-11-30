-- Prove2me | Theorems.hex_18.hex_fd.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_pos
-- name    : PI.UnitaryGroupMassFormula.LocJacTyp.absV_pos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:20:15.25306+00:00
-- url     : https://prove2.me/theorems/18fd5d68-24b4-420a-9a73-7623b1a46194
-- title:
--   Loc Jac Typ: abs V pos
-- statement:
--   The Loc Jac Typ construction uses the abs V pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitAbs.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitAbs.lean#L22-L26

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_40.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain PI.LocJacTyp
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem PI.UnitaryGroupMassFormula.LocJacTyp.absV_pos {x : Fv F v} (hx : x ≠ 0) : 0 < absV v x := by sorry
