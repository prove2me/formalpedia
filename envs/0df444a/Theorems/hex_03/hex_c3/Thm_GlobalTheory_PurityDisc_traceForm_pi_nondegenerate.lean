-- Prove2me | Theorems.hex_03.hex_c3.Thm_GlobalTheory_PurityDisc_traceForm_pi_nondegenerate
-- name    : GlobalTheory.PurityDisc.traceForm_pi_nondegenerate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:22.726828+00:00
-- url     : https://prove2.me/theorems/03c3d2a1-b6dc-4572-a3e4-6b28c27ac97a
-- title:
--   Purity Disc: trace Form pi nondegenerate
-- statement:
--   The Purity Disc construction uses the trace Form pi nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L29-L39

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityDisc
open TensorProduct

theorem GlobalTheory.PurityDisc.traceForm_pi_nondegenerate (K σ : Type) [Field K] [Fintype σ] [DecidableEq σ] :
    (Algebra.traceForm K (σ → K)).Nondegenerate := by sorry
