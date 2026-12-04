-- Prove2me | Theorems.hex_02.hex_fb.Thm_P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59
-- name    : P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:34.967176+00:00
-- url     : https://prove2.me/theorems/02fb4827-ae22-5ada-a24b-eaf720318103
-- title:
--   P2 M Global Theory Fon EE is Unit   5bd346588a59: P2 M Global Theory Fon EE is Unit   5bd346588a59
-- statement:
--   The P2 M Global Theory Fon EE is Unit   5bd346588a59 construction uses the P2 M Global Theory Fon EE is Unit   5bd346588a59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L436-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L436-L437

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
variable (l : ℕ) (O : Type) [CommRing O] (n : ℕ)

theorem P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59 : IsUnit (algebraMap (LetA O n) (EE l O n) letπ) := by sorry

alias «GlobalTheory».«Fon».«EE_isUnit_π» := P2M_GlobalTheory_Fon_EE_isUnit___5bd346588a59
