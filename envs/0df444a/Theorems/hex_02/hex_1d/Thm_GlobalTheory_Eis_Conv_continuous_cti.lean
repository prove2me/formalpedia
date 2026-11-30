-- Prove2me | Theorems.hex_02.hex_1d.Thm_GlobalTheory_Eis_Conv_continuous_cti
-- name    : GlobalTheory.Eis.Conv.continuous_cti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:06.049558+00:00
-- url     : https://prove2.me/theorems/021d8ef0-00ab-5d75-a1e3-d303325da727
-- title:
--   Conv: continuous cti
-- statement:
--   The Conv construction uses the continuous cti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L218-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L218-L220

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
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
variable [TopologicalSpace A] [IsTopologicalRing A]
omit [Nontrivial A]

theorem GlobalTheory.Eis.Conv.continuous_cti {σ : A →+* A} (hσ : Continuous σ) : Continuous (cti (n := n) σ) := by sorry
