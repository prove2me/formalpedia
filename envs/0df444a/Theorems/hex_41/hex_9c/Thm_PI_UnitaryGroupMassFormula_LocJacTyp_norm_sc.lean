-- Prove2me | Theorems.hex_41.hex_9c.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_norm_sc
-- name    : PI.UnitaryGroupMassFormula.LocJacTyp.norm_sc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:33:12.48943+00:00
-- url     : https://prove2.me/theorems/419c8e16-33f1-5a99-a980-815427939141
-- title:
--   Loc Jac Typ: norm sc
-- statement:
--   The Loc Jac Typ construction uses the norm sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitScale.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitScale.lean#L18-L23

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_4a.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_Development
import Definitions.hex_70.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMulAlt
import Definitions.hex_40.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitAbs
import Definitions.hex_0b.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMul
import Definitions.hex_d9.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitScale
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain PI.LocJacTyp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.UnitaryGroupMassFormula.LocJacTyp.norm_sc (hfin : Module.finrank F E = 2) (x : Fv F v) :
    Algebra.norm (Fv F v) (sc (E := E) v x) = x ^ 2 := by sorry
