-- Prove2me | Theorems.hex_44.hex_07.Thm_GlobalTheory_CobEdges_op_const
-- name    : GlobalTheory.CobEdges.op_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:39:23.383771+00:00
-- url     : https://prove2.me/theorems/44079b32-f83b-56cd-af7f-d717c4288eae
-- title:
--   Cob Edges: op const
-- statement:
--   The Cob Edges construction uses the op const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L123-L127

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.CobEdges.op_const {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R} (h : ∀ i, constantCoeff (μ i) = 0)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (i : Fin d) : constantCoeff (op μ u v i) = 0 := by sorry
