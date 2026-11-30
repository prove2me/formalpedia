-- Prove2me | Theorems.hex_0f.hex_70.Thm_PIW_MassDataColumns_idxProdH_of
-- name    : PIW.MassDataColumns.idxProdH_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:08:12.074445+00:00
-- url     : https://prove2.me/theorems/0f70bc5a-972a-53a7-a45f-e00eb8735921
-- title:
--   Mass Data Columns: idx Prod H of
-- statement:
--   The Mass Data Columns construction uses the idx Prod H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxProd.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxProd.lean#L31-L35

import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_de.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxAbs
import Definitions.hex_01.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}

theorem PIW.MassDataColumns.idxProdH_of (hS : SurjH) (hL : LocH) : IdxProdH := by sorry
