-- Prove2me | Theorems.hex_06.hex_02.Thm_PI_UnitaryGroupMassFormula_UJClassFin_lattice_classes_finite_refinement
-- name    : PI.UnitaryGroupMassFormula.UJClassFin.lattice_classes_finite_refinement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:49:18.31975+00:00
-- url     : https://prove2.me/theorems/0602e7d8-366c-5c9e-89b1-29ae1f39c540
-- title:
--   UJClass Fin: lattice classes finite refinement
-- statement:
--   The UJClass Fin construction uses the lattice classes finite refinement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/LatticeClassesFiniteRefinement.lean#L49-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassFiniteness/LatticeClassesFiniteRefinement.lean#L49-L213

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

theorem PI.UnitaryGroupMassFormula.UJClassFin.lattice_classes_finite_refinement : LatFin := by sorry
