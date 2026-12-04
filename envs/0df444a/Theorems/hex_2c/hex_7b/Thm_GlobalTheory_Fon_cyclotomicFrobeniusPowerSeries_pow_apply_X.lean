-- Prove2me | Theorems.hex_2c.hex_7b.Thm_GlobalTheory_Fon_cyclotomicFrobeniusPowerSeries_pow_apply_X
-- name    : GlobalTheory.Fon.cyclotomicFrobeniusPowerSeries_pow_apply_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:51:19.170407+00:00
-- url     : https://prove2.me/theorems/2c7b1886-029c-561a-90d6-71129dfce625
-- title:
--   Fon: cyclotomic Frobenius Power Series pow apply X
-- statement:
--   The Fon construction uses the cyclotomic Frobenius Power Series pow apply X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L58-L61

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ) (R : Type) [CommRing R]

theorem GlobalTheory.Fon.cyclotomicFrobeniusPowerSeries_pow_apply_X (m : ℕ) : (phi0 l R ^ m) X = (1 + X) ^ (l ^ m) - 1 := by sorry
