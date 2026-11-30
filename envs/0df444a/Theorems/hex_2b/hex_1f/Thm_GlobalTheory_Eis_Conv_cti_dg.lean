-- Prove2me | Theorems.hex_2b.hex_1f.Thm_GlobalTheory_Eis_Conv_cti_dg
-- name    : GlobalTheory.Eis.Conv.cti_dg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:03.340595+00:00
-- url     : https://prove2.me/theorems/2b1fccd0-f31c-5884-9335-07a3c4319d38
-- title:
--   Conv: cti dg
-- statement:
--   The Conv construction uses the cti dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L231-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L231-L239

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
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.Eis.Conv.cti_dg {σ : A →+* A} {s : Aˣ} (hs : σ s.1 = s.1) (l : n → ℤ) : cti σ (dg s l) = (dg s l)⁻¹ := by sorry
