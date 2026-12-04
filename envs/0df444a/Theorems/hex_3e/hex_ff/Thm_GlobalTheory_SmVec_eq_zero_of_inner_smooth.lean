-- Prove2me | Theorems.hex_3e.hex_ff.Thm_GlobalTheory_SmVec_eq_zero_of_inner_smooth
-- name    : GlobalTheory.SmVec.eq_zero_of_inner_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:58:37.076385+00:00
-- url     : https://prove2.me/theorems/3eff1c37-da78-5f4a-8613-6b98bb64ea5f
-- title:
--   Sm Vec: eq zero of inner smooth
-- statement:
--   The Sm Vec construction uses the eq zero of inner smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L423-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L423-L425

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SmVec.eq_zero_of_inner_smooth [CompleteSpace H] (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G)
    (hσ : IsURepOn (UJset ε) σ) {y : H} (hy : ∀ u ∈ smSub G (trRep σ P), ⟪u, y⟫_ℂ = 0) : y = 0 := by sorry
