-- Prove2me | Theorems.hex_43.hex_9c.Thm_PI_UnitaryGroupMassFormula_UJClassFin_mat_den
-- name    : PI.UnitaryGroupMassFormula.UJClassFin.mat_den
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:06:46.948795+00:00
-- url     : https://prove2.me/theorems/439c7c1c-5b50-4257-864b-d23ed7779a6a
-- title:
--   UJClass Fin: mat den
-- statement:
--   The UJClass Fin construction uses the mat den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/LatticeClassesFiniteRefinement.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/LatticeClassesFiniteRefinement.lean#L22-L47

import Definitions.hex_e8.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_HermSingleLeft
import Definitions.hex_ba.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_IsIntegralOfIntOE
import Definitions.hex_c6.hex_6d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HermLatFin
import Definitions.hex_e4.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_LatticeClassesFiniteRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexOrder
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassFin
open PI.HermLatFin
variable {E : Type} [Field E] [NumberField E]

theorem PI.UnitaryGroupMassFormula.UJClassFin.mat_den {M : ℕ} (A : Matrix (Fin M) (Fin M) E) : ∃ d : ℕ, 0 < d ∧ ∀ i j, IsIntegral ℤ ((d : E) * A i j) := by sorry
