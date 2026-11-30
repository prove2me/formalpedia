-- Prove2me | Theorems.hex_3f.hex_03.Thm_GlobalTheory_Eis_Conv_mem_upper
-- name    : GlobalTheory.Eis.Conv.mem_upper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:12.098014+00:00
-- url     : https://prove2.me/theorems/3f03a11f-8a5c-561f-ae2d-29a711304f14
-- title:
--   Conv: mem upper
-- statement:
--   The Conv construction uses the mem upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L51-L52

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]

theorem GlobalTheory.Eis.Conv.mem_upper {x : GL ι A} : x ∈ upper e ↔ (cayley e)⁻¹ * x * cayley e ∈ stabGL (diagSub A e) := by sorry
