-- Prove2me | Theorems.hex_32.hex_56.Thm_GlobalTheory_PhiGam_mem_span_pow_smul_top
-- name    : GlobalTheory.PhiGam.mem_span_pow_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:03.694744+00:00
-- url     : https://prove2.me/theorems/325619d4-e9ac-4ba4-890a-6bf323f48b72
-- title:
--   Phi Gam: mem span pow smul top
-- statement:
--   The Phi Gam construction uses the mem span pow smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SubIdBijOfContracting.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SubIdBijOfContracting.lean#L77-L81

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_18.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubIdBijOfContracting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.PhiGam.mem_span_pow_smul_top {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (x : A) (j : ℕ) (m : M) :
    m ∈ (Ideal.span {x} ^ j • ⊤ : Submodule A M) ↔ ∃ y, x ^ j • y = m := by sorry
