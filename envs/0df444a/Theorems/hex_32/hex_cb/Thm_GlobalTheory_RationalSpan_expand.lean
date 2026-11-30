-- Prove2me | Theorems.hex_32.hex_cb.Thm_GlobalTheory_RationalSpan_expand
-- name    : GlobalTheory.RationalSpan.expand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:28.43436+00:00
-- url     : https://prove2.me/theorems/32cbff86-c6e5-400b-b681-a382a9ac993d
-- title:
--   Rational Span: expand
-- statement:
--   The Rational Span construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalMatrixEigenspaceImageSpannedRational.lean#L9-L24

import Mathlib
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_e3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixEigenspaceImageSpannedRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.RationalSpan
open Classical

theorem GlobalTheory.RationalSpan.expand {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} {s : Type}
    (b : Module.Basis s K L) (v : Fin n → L) :
    v = ∑ j ∈ Finset.univ.biUnion (fun i => (b.repr (v i)).support),
      b j • (fun i => algebraMap K L (b.repr (v i) j)) := by sorry
