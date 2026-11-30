-- Prove2me | solution 1 for PIW.AdelClassFin.lattice_m_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:28:56.787698+00:00
-- url     : https://prove2.me/submissions/c062587e-75e9-46b0-83cd-3e44543407c4

import Mathlib
import Definitions.hex_0b.hex_61.Def_Formalism_PeriodIntegrals_AdelClassFin
import Definitions.hex_c0.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StGenusOf
import Definitions.hex_34.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictPlan
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_18.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictInter
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_6e.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictGen
import Definitions.hex_fe.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictTop
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Theorems.hex_6a.hex_e8.Thm_PIW_AdelClassFin_lattice_denominator
import Theorems.hex_66.hex_23.Thm_PIW_AdelClassFin_lattice_dense
import Theorems.hex_64.hex_b0.Thm_PIW_AdelClassFin_mGen_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PIW PIW.AdelClassFin
namespace PIW.AdelClassFin
theorem _root_.solution : MGen := mGen_of lattice_denominator lattice_dense
end PIW.AdelClassFin
