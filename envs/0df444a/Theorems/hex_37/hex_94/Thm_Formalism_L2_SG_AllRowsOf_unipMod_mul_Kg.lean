-- Prove2me | Theorems.hex_37.hex_94.Thm_Formalism_L2_SG_AllRowsOf_unipMod_mul_Kg
-- name    : Formalism.L2.SG.AllRowsOf.unipMod_mul_Kg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:48:20.878872+00:00
-- url     : https://prove2.me/theorems/37945238-3ec6-56c5-a452-7f43d6afcba5
-- title:
--   All Rows Of: unip Mod mul Kg
-- statement:
--   The All Rows Of construction uses the unip Mod mul Kg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L917-L948
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L917-L948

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
open Matrix
open scoped TensorProduct
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.AllRowsOf.unipMod_mul_Kg {l : ℕ} {y z : X.B.I.Gf} (hyK : y ∈ X.B.I.Kset) (hy : X.B.I.UnipMod l y)
    (hz : z ∈ X.B.I.Kg l) : X.B.I.UnipMod l (y * z) := by sorry
