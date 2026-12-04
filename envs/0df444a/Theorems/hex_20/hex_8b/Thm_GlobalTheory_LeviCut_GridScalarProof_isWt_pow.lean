-- Prove2me | Theorems.hex_20.hex_8b.Thm_GlobalTheory_LeviCut_GridScalarProof_isWt_pow
-- name    : GlobalTheory.LeviCut.GridScalarProof.isWt_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:21.428491+00:00
-- url     : https://prove2.me/theorems/208b076d-c5b5-5cfc-b7c5-dfa41d995b08
-- title:
--   Grid Scalar Proof: is Wt pow
-- statement:
--   The Grid Scalar Proof construction uses the is Wt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L98-L110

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

theorem GlobalTheory.LeviCut.GridScalarProof.isWt_pow {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} (he : GlRel N e) {c d : ℕ} (hc : c < N) (hd : d < N)
    {μ : ℕ → ℤ} {x : V} (hx : IsWt N e μ x) (k : ℕ) :
    IsWt N e (fun m => μ m + (k : ℤ) * ((if m = c then 1 else 0) - (if m = d then 1 else 0))) ((e c d ^ k) x) := by sorry
