-- Prove2me | solution 1 for PI.EF.localLemma_of_helpers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:12.154545+00:00
-- url     : https://prove2.me/submissions/9d8a15aa-840e-4ae5-81a9-e3d291841728

import Mathlib
import Definitions.hex_3e.hex_8b.Def_Formalism_PeriodIntegrals_DiscIn
import Definitions.hex_66.hex_c9.Def_Formalism_PeriodIntegrals_ZerosWindowIn
import Definitions.hex_0f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_Assemble
import Definitions.hex_28.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronGlue
import Definitions.hex_f3.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LocalProofs
import Definitions.hex_49.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LogWindowLe
import Definitions.hex_d3.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthFinal
import Definitions.hex_29.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LocalLemmaOfHelpers
import Theorems.hex_48.hex_1e.Thm_PI_EF_lGrowth_of
import Theorems.hex_d3.hex_00.Thm_PI_EF_localAbstract_of
import Theorems.hex_cf.hex_4e.Thm_PI_EF_localLemma_of
import Theorems.hex_f4.hex_0b.Thm_PI_EF_zeroLocus
import Theorems.hex_2a.hex_af.Thm_PI_EF_zetaGrowth_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF
namespace PI.EF
theorem _root_.solution (hZW : PI.ZerosWindow) (hDF : PI.DiscFactor) (hDL : PI.DiscLog)
    (hLB : PI.LBoundRight) (hZB : PI.ZetaBoundRight) (hLI : PI.LInvRight) :
    ∃ C, 0 < C ∧ LocalLemma C :=
  localLemma_of hLI (localAbstract_of hDF hDL)
    ⟨7, max 300000 53946, by norm_num, lt_max_of_lt_left (by norm_num),
      lGrowth_of hLB (zetaGrowth_of hZB)⟩ zeroLocus hZW
end PI.EF
