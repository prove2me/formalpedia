-- Prove2me | solution 2 for GlobalTheory.T.cokernel_sequence_operator_sequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:21.894294+00:00
-- url     : https://prove2.me/submissions/806d7955-4c3a-465a-9b12-0b974edafeb9

import Mathlib
import Definitions.hex_2f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequence
import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_72.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequenceStatement
import Theorems.hex_7d.hex_63.Thm_GlobalTheory_CompanionTheory_GE_UV_cokOpSeq
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : AlgebraicGeometry.Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)} {d : ℕ} (hM : GlobalTheory.CompanionTheory.GE.OpSeq (k + 1) M T d), GlobalTheory.CompanionTheory.GE.OpSeq k (GlobalTheory.CompanionTheory.GE.UV.cokSeq M T) (GlobalTheory.CompanionTheory.GE.UV.cokOps hM.comm) d := by
  first | exact @GlobalTheory.CompanionTheory.GE.UV.cokOpSeq | exact GlobalTheory.CompanionTheory.GE.UV.cokOpSeq | (intros; apply GlobalTheory.CompanionTheory.GE.UV.cokOpSeq <;> assumption)
end _root_.GlobalTheory.T
