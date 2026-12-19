-- Prove2me | Theorems.hex_39.hex_93.Thm_P2M_GlobalTheory_KZ_AutoPin_cg_sub__428d648d9575
-- name    : P2M_GlobalTheory_KZ_AutoPin_cg_sub__428d648d9575
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:47:58.436573+00:00
-- url     : https://prove2.me/theorems/39939aa8-5ab9-5c44-ad8a-dc3f2583a8b9
-- title:
--   P2 M Global Theory KZ Auto Pin cg sub  428d648d9575: P2 M Global Theory KZ Auto Pin cg sub  428d648d9575
-- statement:
--   The P2 M Global Theory KZ Auto Pin cg sub  428d648d9575 construction uses the P2 M Global Theory KZ Auto Pin cg sub  428d648d9575 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L182-L186

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_KZ_AutoPin_cg_sub__428d648d9575 {k : ℕ} {a b a' b' : Qbar l} (h : Cg k a b) (h' : Cg k a' b') : Cg k (a - a') (b - b') := by sorry

alias «GlobalTheory».«KZ».«AutoPin».«cg_sub'» := P2M_GlobalTheory_KZ_AutoPin_cg_sub__428d648d9575
