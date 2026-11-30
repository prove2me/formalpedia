-- Prove2me | Theorems.hex_06.hex_d6.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gmap_one__d26787b91f31
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gmap_one__d26787b91f31
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:52:44.699837+00:00
-- url     : https://prove2.me/theorems/06d69a06-c8a0-5d7c-bdc7-9598732a5c10
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W gmap one  d26787b91f31: P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W gmap one  d26787b91f31
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W gmap one  d26787b91f31 construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W gmap one  d26787b91f31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowsMassOfParts.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowsMassOfParts.lean#L53-L57

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_ac.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOf
import Definitions.hex_02.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FieldDictionaryHolds
import Definitions.hex_d1.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gmap_one__d26787b91f31 {V1 : Type} [AddCommGroup V1] [Module D.host.E V1] [Module (𝓞 D.host.E) V1]
    [IsScalarTower (𝓞 D.host.E) D.host.E V1] (M : Submodule (𝓞 D.host.E) V1) :
    Formalism.HermitianLatticesTheory.gmap (1 : V1 ≃ₗ[D.host.E] V1) M = M := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«RowsMassW».«gmap_one'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gmap_one__d26787b91f31
