-- Prove2me | Theorems.hex_0d.hex_b7.Thm_CompanionTheory_Pf1_SegRepC_Twist_exists_nabs_ne_one
-- name    : CompanionTheory.Pf1.SegRepC.Twist.exists_nabs_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:15:14.547587+00:00
-- url     : https://prove2.me/theorems/0db77848-4090-5913-a171-24edf7f52dd7
-- title:
--   Twist: exists nabs ne one
-- statement:
--   The Twist construction uses the exists nabs ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/ExistsNabsNeOne.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/ExistsNabsNeOne.lean#L19-L21

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_ff.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosOfSocle
import Definitions.hex_2d.hex_8c.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_ExistsNabsNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel Matrix
open CompanionTheory CompanionTheory.Pf1 CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.Twist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Pf1.SegRepC.Twist.exists_nabs_ne_one : ∃ x : kˣ, nabs k x ≠ 1 := by sorry
