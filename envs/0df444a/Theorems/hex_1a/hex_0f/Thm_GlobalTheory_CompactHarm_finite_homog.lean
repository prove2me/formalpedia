-- Prove2me | Theorems.hex_1a.hex_0f.Thm_GlobalTheory_CompactHarm_finite_homog
-- name    : GlobalTheory.CompactHarm.finite_homog
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:13.260286+00:00
-- url     : https://prove2.me/theorems/1a0f578a-d2c7-474f-94d7-63d1c6b9ed8e
-- title:
--   Compact Harm: finite homog
-- statement:
--   The Compact Harm construction uses the finite homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L69-L71

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.finite_homog [Finite σ] (d : ℕ) : FiniteDimensional ℂ (homogeneousSubmodule σ ℂ d) := by sorry
