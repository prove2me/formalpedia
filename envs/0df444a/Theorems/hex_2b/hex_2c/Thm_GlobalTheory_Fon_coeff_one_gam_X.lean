-- Prove2me | Theorems.hex_2b.hex_2c.Thm_GlobalTheory_Fon_coeff_one_gam_X
-- name    : GlobalTheory.Fon.coeff_one_gam_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:50:02.373298+00:00
-- url     : https://prove2.me/theorems/2b2c2ae3-8324-5415-a17c-4430f1c934a6
-- title:
--   Fon: coeff one gam X
-- statement:
--   The Fon construction uses the coeff one gam X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L90-L91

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
variable {l} [Fact l.Prime] [Algebra ℤ_[l] R]

theorem GlobalTheory.Fon.coeff_one_gam_X (c : ℤ_[l]) : coeff 1 (gam R c X) = algebraMap ℤ_[l] R c := by sorry
