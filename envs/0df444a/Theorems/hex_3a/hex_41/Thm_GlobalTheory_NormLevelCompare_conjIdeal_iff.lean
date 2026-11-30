-- Prove2me | Theorems.hex_3a.hex_41.Thm_GlobalTheory_NormLevelCompare_conjIdeal_iff
-- name    : GlobalTheory.NormLevelCompare.conjIdeal_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:09.809418+00:00
-- url     : https://prove2.me/theorems/3a41cb50-12aa-5abc-9ae9-eaffd504dcdc
-- title:
--   Norm Level Compare: conj Ideal iff
-- statement:
--   The Norm Level Compare construction uses the conj Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L529-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L529-L542

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]

theorem GlobalTheory.NormLevelCompare.conjIdeal_iff (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {c : K ≃ₐ[ℚ] K} (hc : c δ = -δ)
    (𝔐 𝔐' : Ideal (𝓞 K)) :
    (∀ x : 𝓞 K, x ∈ 𝔐' ↔ ∃ y ∈ 𝔐, algebraMap (𝓞 K) E x =
      IsCMField.complexConj E (algebraMap (𝓞 K) E y)) ↔ 𝔐' = IndefiniteRowSideFullHecke.IdeleNormTraceForm.conjIdeal c 𝔐 := by sorry
