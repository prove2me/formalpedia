-- Prove2me | Theorems.hex_3d.hex_86.Thm_GlobalTheory_DiscSpec_ByClassModel_byClass_iff
-- name    : GlobalTheory.DiscSpec.ByClassModel.byClass_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:46.314146+00:00
-- url     : https://prove2.me/theorems/3d865a2a-b256-5f34-9f74-8e32d0eb1143
-- title:
--   By Class Model: by Class iff
-- statement:
--   The By Class Model construction uses the by Class iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsSpehOfOfIsQuotOf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/IsSpehOfOfIsQuotOf.lean#L31-L32

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem GlobalTheory.DiscSpec.ByClassModel.byClass_iff : GlobalTheory.Published.ResidualSpectrumByClass ↔
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ), 1 ≤ N → Clauses E N := by sorry
