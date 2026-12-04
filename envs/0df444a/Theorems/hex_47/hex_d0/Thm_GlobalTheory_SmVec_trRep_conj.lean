-- Prove2me | Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmVec_trRep_conj
-- name    : GlobalTheory.SmVec.trRep_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:58:55.73885+00:00
-- url     : https://prove2.me/theorems/47d0783f-0a94-5996-bf31-6f51514672e2
-- title:
--   Sm Vec: tr Rep conj
-- statement:
--   The Sm Vec construction uses the tr Rep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfInnerSmooth.lean#L288-L293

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

theorem GlobalTheory.SmVec.trRep_conj (hP : IsUnit P) (g : Matrix (Fin n) (Fin n) ℂ) : trRep σ P (P⁻¹ * g * P) = σ g := by sorry
