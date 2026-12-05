-- Prove2me | Theorems.hex_3a.hex_cb.Thm_GlobalTheory_LeviCut_GridScalarProof_adj_mem_vanSub
-- name    : GlobalTheory.LeviCut.GridScalarProof.adj_mem_vanSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:13.576669+00:00
-- url     : https://prove2.me/theorems/3acb892b-5e26-5040-b975-5333642760a7
-- title:
--   Grid Scalar Proof: adj mem van Sub
-- statement:
--   The Grid Scalar Proof construction uses the adj mem van Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L48-L59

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

theorem GlobalTheory.LeviCut.GridScalarProof.adj_mem_vanSub {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} (he : GlRel N e)
    {c d : ℕ} (hc : c < N) (hd : d < N) (hs : c ∈ s ↔ d ∈ s) {U : Module.End ℚ V}
    (hU : U ∈ vanSub N e lam s) : adj (e c d) U ∈ vanSub N e lam s := by sorry
