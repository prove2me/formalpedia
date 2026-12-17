-- Prove2me | Theorems.hex_2c.hex_af.Thm_GlobalTheory_T_unit_at_of_divisor_relation
-- name    : GlobalTheory.T.unit_at_of_divisor_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:33:46.696482+00:00
-- url     : https://prove2.me/theorems/2caf94cd-67c0-549d-8838-593e6934bb17
-- title:
--   T: unit at of divisor relation
-- statement:
--   The T construction uses the unit at of divisor relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfDivisorRelationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtOfDivisorRelationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_ff.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelationStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unit_at_of_divisor_relation : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (ι : Type) [Fintype ι] (DM : Y.Dv) (D : ι → Y.Dv) (q : ℕ) (b : ι → ℤ) (x : Y.X) (fM : Y.Fn) (f : ι → Y.Fn), q • DM = ∑ i, b i • D i → DM.GeneratesAt x fM → (∀ i, (D i).GeneratesAt x (f i)) → UnitAt x (fM ^ q / ∏ i, f i ^ b i) := by sorry
