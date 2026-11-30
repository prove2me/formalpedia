-- Prove2me | Theorems.hex_41.hex_5a.Thm_PI_LocFramePrimWork_DiffLoc_psi_mul
-- name    : PI.LocFramePrimWork.DiffLoc_psi_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:16:06.855107+00:00
-- url     : https://prove2.me/theorems/415a3ac0-4109-4842-b70f-edbbdd5dc22a
-- title:
--   Loc Frame Prim Work: Diff Loc psi mul
-- statement:
--   The Loc Frame Prim Work construction uses the Diff Loc psi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L63-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L63-L89

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_a5.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_DiffLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.LocFramePrimWork.DiffLoc_psi_mul (I J : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) :
    DiffLoc_psi v ((I * J : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E) =
      DiffLoc_psi v (I : Set E) * DiffLoc_psi v (J : Set E) := by sorry
