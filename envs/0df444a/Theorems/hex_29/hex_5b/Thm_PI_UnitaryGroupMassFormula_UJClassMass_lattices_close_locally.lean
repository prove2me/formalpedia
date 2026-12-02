-- Prove2me | Theorems.hex_29.hex_5b.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lattices_close_locally
-- name    : PI.UnitaryGroupMassFormula.UJClassMass.lattices_close_locally
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:50:54.048621+00:00
-- url     : https://prove2.me/theorems/295b93d8-067f-4ef1-b55b-f25de18687ad
-- title:
--   UJClass Mass: lattices close locally
-- statement:
--   The UJClass Mass construction uses the lattices close locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/LatticesCloseLocally.lean#L37-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/LatticesCloseLocally.lean#L37-L136

import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermCL
import Definitions.hex_b3.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_GmapLeLocS
import Definitions.hex_e4.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_LatticeClassesFiniteRefinement
import Definitions.hex_0d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LatticesCloseLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PI.UJClassMass Formalism.HermitianLatticesTheory PI.UnitaryGroupMassFormula.UJClassFin
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass

theorem PI.UnitaryGroupMassFormula.UJClassMass.lattices_close_locally : LatClose := by sorry
