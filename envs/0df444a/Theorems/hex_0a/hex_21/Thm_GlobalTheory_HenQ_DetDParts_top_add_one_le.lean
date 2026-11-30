-- Prove2me | Theorems.hex_0a.hex_21.Thm_GlobalTheory_HenQ_DetDParts_top_add_one_le
-- name    : GlobalTheory.HenQ.DetDParts.top_add_one_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:33:46.113072+00:00
-- url     : https://prove2.me/theorems/0a21ae1e-d912-4aa1-a3da-e104fa7dfeb1
-- title:
--   Det DParts: top add one le
-- statement:
--   The Det DParts construction uses the top add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDIsTestAndIntegralParts.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDIsTestAndIntegralParts.lean#L23-L23

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDIsTestAndIntegralParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.DetDParts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.HenQ.DetDParts.top_add_one_le : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by sorry
