-- Prove2me | Theorems.hex_23.hex_a7.Thm_GlobalTheory_HubLoc_cBnum_le_thirty
-- name    : GlobalTheory.HubLoc.cBnum_le_thirty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:11.870507+00:00
-- url     : https://prove2.me/theorems/23a7438b-b07e-48ca-88ef-1b06270c1f13
-- title:
--   Hub Loc: c Bnum le thirty
-- statement:
--   The Hub Loc construction uses the c Bnum le thirty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatLogFloorExpLe.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatLogFloorExpLe.lean#L39-L60

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_bb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatLogFloorExpLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.HubLoc Module
open GlobalTheory GlobalTheory.HubLoc
open NumberField IsDedekindDomain Module

theorem GlobalTheory.HubLoc.cBnum_le_thirty : ∀ (l t N : ℕ) (L : ℝ), 2 ≤ l → 1 ≤ t → 1 ≤ N →
    1 ≤ L → (_root_.GlobalTheory.HubLoc.cBnum l ⌊2 * Real.exp L⌋₊ t N : ℝ) ≤ 30 * t * N * L := by sorry
