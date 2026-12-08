-- Prove2me | Theorems.hex_2b.hex_f4.Thm_GlobalTheory_HCKTypes_Rel_sum
-- name    : GlobalTheory.HCKTypes.Rel.sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:01:06.477796+00:00
-- url     : https://prove2.me/theorems/2bf4ef94-520b-55d7-8129-04aa933bc52b
-- title:
--   Rel: sum
-- statement:
--   The Rel construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyMaximalCompactCasimirKillsKType.lean#L122-L130

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.HCKTypes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (W : Submodule ℂ (Kinf E a → ℂ))
variable {W}

theorem GlobalTheory.HCKTypes.Rel.sum {ι : Type} (s : Finset ι) {o : ι → Module.End ℂ (Sm E a)} {O : ι → Module.End ℂ (Vsp W)}
    (h : ∀ i ∈ s, Rel (o i) (O i)) : Rel (∑ i ∈ s, o i) (∑ i ∈ s, O i) := by sorry
