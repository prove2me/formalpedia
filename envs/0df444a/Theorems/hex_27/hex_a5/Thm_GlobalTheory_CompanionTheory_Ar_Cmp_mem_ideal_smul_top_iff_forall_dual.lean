-- Prove2me | Theorems.hex_27.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_mem_ideal_smul_top_iff_forall_dual
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.mem_ideal_smul_top_iff_forall_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:37.729538+00:00
-- url     : https://prove2.me/theorems/27a599fe-71a3-4288-b698-ea00e9e1ae46
-- title:
--   Cmp: mem ideal smul top iff forall dual
-- statement:
--   The Cmp construction uses the mem ideal smul top iff forall dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemIdealSmulTopIffForallDual.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemIdealSmulTopIffForallDual.lean#L8-L25

import Mathlib
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.mem_ideal_smul_top_iff_forall_dual {O : Type*} [CommRing O] {L : Type*} [AddCommGroup L]
    [Module O L] [Module.Finite O L] [Module.Projective O L] (𝔟 : Ideal O) (x : L) :
    x ∈ 𝔟 • (⊤ : Submodule O L) ↔ ∀ φ : L →ₗ[O] O, φ x ∈ 𝔟 := by sorry
