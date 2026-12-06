-- Prove2me | solution 2 for GlobalTheory.TorFin.NilAdj.sq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:48:11.541234+00:00
-- url     : https://prove2.me/submissions/4f9dbe96-5fd5-41e3-83ff-b1ee971d19c8

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj
namespace GlobalTheory.TorFin.NilAdj
theorem _root_.solution {n : ℕ} {J Y : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} (hY : Y ∈ nilRad J x) :
    Y * Y ∈ nilRad J x := by
  obtain ⟨h1, h2, h3⟩ := hY
  refine ⟨by rw [← mulVec_mulVec, h1, mulVec_zero], by rw [← vecMul_vecMul, h2, zero_vecMul], fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := h3 v hv
  exact ⟨0, by rw [← mulVec_mulVec, ha, mulVec_smul, h1, smul_zero, zero_smul]⟩
end GlobalTheory.TorFin.NilAdj
