-- Prove2me | Theorems.hex_14.hex_3c.Thm_Formalism_L2_SG_AllRowsOf_thirdTieNumbers_allRows
-- name    : Formalism.L2.SG.AllRowsOf.thirdTieNumbers_allRows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:56.238544+00:00
-- url     : https://prove2.me/theorems/143c35b0-3b8d-5349-a639-f234f111955c
-- title:
--   All Rows Of: third Tie Numbers all Rows
-- statement:
--   The All Rows Of construction uses the third Tie Numbers all Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L531-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L531-L532

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
variable {X} {ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ} {hJ : EJIdem D ψ₀} {hU : EtUniv X} {hO : EtOne X ψ₀}
  {hI : EtInt X} {hL : RowsLab X}

theorem Formalism.L2.SG.AllRowsOf.thirdTieNumbers_allRows : LabelCountSpace (allRowsOf X ψ₀ hJ hU hO hI hL).toAt := by sorry
