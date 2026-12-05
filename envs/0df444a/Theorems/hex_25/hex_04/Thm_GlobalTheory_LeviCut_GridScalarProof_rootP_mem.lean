-- Prove2me | Theorems.hex_25.hex_04.Thm_GlobalTheory_LeviCut_GridScalarProof_rootP_mem
-- name    : GlobalTheory.LeviCut.GridScalarProof.rootP_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:06.091099+00:00
-- url     : https://prove2.me/theorems/2504e16e-9631-5b7d-b152-1f5a2bcab651
-- title:
--   Grid Scalar Proof: root P mem
-- statement:
--   The Grid Scalar Proof construction uses the root P mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L82-L85

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.rootP_mem {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} (he : GlRel N e)
    {i j : ℕ} (hi : i < N) (hj : j < N) (hs : i ∈ s ↔ j ∈ s) (K : ℕ) :
    ∀ U ∈ vanSub N e lam s, rootP (fun c d => adj (e c d)) K i j U ∈ vanSub N e lam s := by sorry
