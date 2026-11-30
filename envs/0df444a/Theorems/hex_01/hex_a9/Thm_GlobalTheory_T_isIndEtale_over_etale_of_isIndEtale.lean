-- Prove2me | Theorems.hex_01.hex_a9.Thm_GlobalTheory_T_isIndEtale_over_etale_of_isIndEtale
-- name    : GlobalTheory.T.isIndEtale_over_etale_of_isIndEtale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:49.396133+00:00
-- url     : https://prove2.me/theorems/01a93b42-547f-506b-b5fb-486b930a709b
-- title:
--   T: is Ind Etale over etale of is Ind Etale
-- statement:
--   The T construction uses the is Ind Etale over etale of is Ind Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIndEtaleOverEtaleOfIsIndEtaleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIndEtaleOverEtaleOfIsIndEtaleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtale
import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIndEtale_over_etale_of_isIndEtale : ∀ (A W O : Type) [CommRing A] [CommRing W] [CommRing O] [Algebra A W] [Algebra A O] [Algebra W O] [IsScalarTower A W O] [Algebra.Etale A W], GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap A O) → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap W O) := by sorry
