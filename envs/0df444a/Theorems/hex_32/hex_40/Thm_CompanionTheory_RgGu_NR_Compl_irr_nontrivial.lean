-- Prove2me | Theorems.hex_32.hex_40.Thm_CompanionTheory_RgGu_NR_Compl_irr_nontrivial
-- name    : CompanionTheory.RgGu.NR.Compl.irr_nontrivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:47:32.493069+00:00
-- url     : https://prove2.me/theorems/3240e4f6-84dd-434d-afd3-fb8eed926a76
-- title:
--   Compl: irr nontrivial
-- statement:
--   The Compl construction uses the irr nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComplementaryOf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ComplementaryOf.lean#L19-L23

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_a1.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermApply
import Definitions.hex_ff.hex_ad.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComplementaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open CompanionTheory.RgGu.NR.Compl
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem CompanionTheory.RgGu.NR.Compl.irr_nontrivial {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) : Nontrivial V := by sorry
