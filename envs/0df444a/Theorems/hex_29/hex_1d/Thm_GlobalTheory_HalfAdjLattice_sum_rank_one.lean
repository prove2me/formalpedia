-- Prove2me | Theorems.hex_29.hex_1d.Thm_GlobalTheory_HalfAdjLattice_sum_rank_one
-- name    : GlobalTheory.HalfAdjLattice.sum_rank_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:56:40.455793+00:00
-- url     : https://prove2.me/theorems/291d164a-a1a6-578d-a57e-5e6c5f4271e7
-- title:
--   Half Adj Lattice: sum rank one
-- statement:
--   The Half Adj Lattice construction uses the sum rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdempotentSumSelfDualFramesBound.lean#L16-L41

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat

theorem GlobalTheory.HalfAdjLattice.sum_rank_one {R : Type} [CommRing R] (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) {m n N : ℕ}
    (Gs Gi : Matrix (Fin n) (Fin n) R) (Gt : Matrix (Fin m) (Fin m) R)
    (hGi : (Gi.map σ)ᵀ = Gi) (hGt : (Gt.map σ)ᵀ = Gt) (h : Gi * Gs = 1) (M : Matrix (Fin m) (Fin n) R)
    (g s : Fin N → Fin m → R) (hb : ∑ k, vecMulVec (g k) (vecMul (fun a => σ (s k a)) Gt) = 1)
    (z w : R) (hM : (w * σ z) • M = M) :
    ∑ k, w • vecMulVec (g k) (vecMul (fun a => σ ((z • ((Gi * (M.map σ)ᵀ * Gt) *ᵥ s k)) a)) Gs) = M := by sorry
