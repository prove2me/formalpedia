-- Prove2me | solution 1 for finite_order_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:30:24.301089+00:00
-- url     : https://prove2.me/submissions/6234aad3-1715-4c4d-9f94-868761f27aab

import Mathlib
import Definitions.hex_78.hex_3d.Def_Formalism_PeriodIntegrals_FinOrdAd
import Definitions.hex_ce.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicFiniteOrder_Assembly
import Definitions.hex_0a.hex_bc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitKron
import Definitions.hex_46.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PowBddInt
import Definitions.hex_0a.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TensCpctDen
import Definitions.hex_d6.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DefPosDef
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
import Theorems.hex_ed.hex_16.Thm_PI_finOrdAd_of
import Theorems.hex_9f.hex_40.Thm_positive_definite_form
import Theorems.hex_53.hex_bc.Thm_power_bounded_integral
import Theorems.hex_47.hex_4d.Thm_tensor_compact_dense
import Theorems.hex_39.hex_99.Thm_unit_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FinOrdAd :=
  PI.finOrdAd_of unit_kronecker power_bounded_integral tensor_compact_dense positive_definite_form
