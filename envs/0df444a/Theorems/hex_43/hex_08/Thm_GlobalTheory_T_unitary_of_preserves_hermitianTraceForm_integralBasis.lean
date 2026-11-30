-- Prove2me | Theorems.hex_43.hex_08.Thm_GlobalTheory_T_unitary_of_preserves_hermitianTraceForm_integralBasis
-- name    : GlobalTheory.T.unitary_of_preserves_hermitianTraceForm_integralBasis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:52:06.687892+00:00
-- url     : https://prove2.me/theorems/43085748-34f0-5a8b-8dfd-f79b205daaf4
-- title:
--   T: unitary of preserves hermitian Trace Form integral Basis
-- statement:
--   The T construction uses the unitary of preserves hermitian Trace Form integral Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement.lean#L7-L10

import Mathlib
import Definitions.hex_0e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasi
import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_of_preserves_hermitianTraceForm_integralBasis : ∀ (I : AutInst) {N : ℕ} (e : Fin N → Fin I.n → I.E) (M : Matrix (Fin I.n) (Fin I.n) I.E), IsZBasis I e →
    (∀ i j, trForm I (M *ᵥ e i) (M *ᵥ e j) = trForm I (e i) (e j)) →
    Formalism.UG.cT (starRingEnd I.E) M * I.J * M = I.J := by sorry
