-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.row_lattice_mass_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:16.37034+00:00
-- url     : https://prove2.me/submissions/b9d44167-1355-4029-af6d-706dfb80c1bc

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_cb.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMassHolds
import Theorems.hex_fb.hex_54.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_Mof_isLattice
import Theorems.hex_0a.hex_50.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_Mof_unimod
import Theorems.hex_0a.hex_55.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_zbar_mem
import Theorems.hex_96.hex_96.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_zbar_prim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
theorem _root_.solution : RowM := by
  intro D u F0 Λ hrow
  obtain ⟨_, ⟨hL, hU, ⟨hz, _⟩, hconv⟩, _⟩ := hrow
  exact ⟨Mof_isLattice D F0 Λ hL, Mof_unimod D F0 Λ hL hU, zbar_mem D F0 Λ hz,
    zbar_prim D F0 Λ hconv.2⟩
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
