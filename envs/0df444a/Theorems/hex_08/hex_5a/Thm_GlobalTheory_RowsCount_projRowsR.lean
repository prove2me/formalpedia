-- Prove2me | Theorems.hex_08.hex_5a.Thm_GlobalTheory_RowsCount_projRowsR
-- name    : GlobalTheory.RowsCount.projRowsR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:49.624167+00:00
-- url     : https://prove2.me/theorems/085a9f87-a60b-4389-b774-47cbfdbef142
-- title:
--   Rows Count: proj Rows R
-- statement:
--   The Rows Count construction uses the proj Rows R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DEqFinrankHHX.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DEqFinrankHHX.lean#L23-L25

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_80.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhSchurConv
import Definitions.hex_c5.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhConvProj
import Definitions.hex_6c.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhProdConv
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhLocOfIntegrablePh
import Definitions.hex_88.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DEqFinrankHHX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.RowsCount
open Formalism Formalism.L2 Formalism.L2.SG

theorem GlobalTheory.RowsCount.projRowsR : Formalism.L2.SG.ProjRows.ProjRowsR := by sorry
