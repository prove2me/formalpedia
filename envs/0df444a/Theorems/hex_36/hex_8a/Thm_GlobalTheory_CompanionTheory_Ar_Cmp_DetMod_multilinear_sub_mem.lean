-- Prove2me | Theorems.hex_36.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_multilinear_sub_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.multilinear_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:24.054187+00:00
-- url     : https://prove2.me/theorems/368af71f-18e2-468d-92e5-4412cad8fc57
-- title:
--   Det Mod: multilinear sub mem
-- statement:
--   The Det Mod construction uses the multilinear sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L8-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L8-L46

import Mathlib
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.DetMod

theorem GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.multilinear_sub_mem {O V W ι : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [AddCommGroup W] [Module O W] [Fintype ι] [DecidableEq ι]
    (f : MultilinearMap O (fun _ : ι => V) W) (Λ : Submodule O V) (I : Submodule O W)
    (𝔞 : Ideal O) (hI : ∀ z : ι → V, (∀ i, z i ∈ Λ) → f z ∈ I)
    (x y : ι → V) (hx : ∀ i, x i ∈ Λ) (hxy : ∀ i, y i - x i ∈ 𝔞 • Λ) :
    f y - f x ∈ 𝔞 • I := by sorry
