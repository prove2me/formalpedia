-- Prove2me | Theorems.hex_43.hex_7c.Thm_GlobalTheory_TorsionForm_FlatAcyc_Cross_wedge_finsum
-- name    : GlobalTheory.TorsionForm.FlatAcyc.Cross.wedge_finsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:18.315399+00:00
-- url     : https://prove2.me/theorems/437cb3f8-e418-5bde-80d1-b23c532ed6e3
-- title:
--   Cross: wedge finsum
-- statement:
--   The Cross construction uses the wedge finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedDbarPartialCommutation.lean#L12-L13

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

theorem GlobalTheory.TorsionForm.FlatAcyc.Cross.wedge_finsum {m : ℕ} {ι : Type} (s : Finset ι) (i : Fin m) (w : ι → Ext m) :
    wedge i (∑ k ∈ s, w k) = ∑ k ∈ s, wedge i (w k) := by sorry
