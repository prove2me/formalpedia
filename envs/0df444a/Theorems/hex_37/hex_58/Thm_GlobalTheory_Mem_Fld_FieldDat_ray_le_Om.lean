-- Prove2me | Theorems.hex_37.hex_58.Thm_GlobalTheory_Mem_Fld_FieldDat_ray_le_Om
-- name    : GlobalTheory.Mem.Fld.FieldDat.ray_le_Om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:57:09.90241+00:00
-- url     : https://prove2.me/theorems/3758e3b0-84b3-5657-8c61-3d157fedb84b
-- title:
--   Field Dat: ray le Om
-- statement:
--   The Field Dat construction uses the ray le Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L479-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FixedCoefficientFieldInComplex.lean#L479-L479

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
open GlobalTheory.Mem.Fld.FieldDat
variable {P : Pre} (D : FieldDat P)

theorem GlobalTheory.Mem.Fld.FieldDat.ray_le_Om : D.ray ≤ D.Om := by sorry
