-- Prove2me | Theorems.hex_15.hex_49.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_contr_finsum
-- name    : GlobalTheory.TorsionForm.FlatAcyc.Cross.contr_finsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:12.841574+00:00
-- url     : https://prove2.me/theorems/1549cc63-d208-5f7c-80f2-7689b753cb0a
-- title:
--   Cross: contr finsum
-- statement:
--   The Cross construction uses the contr finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L15-L16

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross

theorem GlobalTheory.TorsionForm.FlatAcyc.Cross.contr_finsum {m : ℕ} {ι : Type} (s : Finset ι) (i : Fin m) (w : ι → Ext m) :
    contr i (∑ k ∈ s, w k) = ∑ k ∈ s, contr i (w k) := by sorry
