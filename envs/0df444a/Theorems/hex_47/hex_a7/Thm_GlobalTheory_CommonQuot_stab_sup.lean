-- Prove2me | Theorems.hex_47.hex_a7.Thm_GlobalTheory_CommonQuot_stab_sup
-- name    : GlobalTheory.CommonQuot.stab_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:42:25.017491+00:00
-- url     : https://prove2.me/theorems/47a72a38-a3e6-5a14-92dc-90521b8e9e4d
-- title:
--   Common Quot: stab sup
-- statement:
--   The Common Quot construction uses the stab sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L281-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L281-L285

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}

theorem GlobalTheory.CommonQuot.stab_sup {X : GKMod p q} {A B : Submodule ℂ X.V} (hA : ∀ Z, ∀ y ∈ A, X.act Z y ∈ A)
    (hB : ∀ Z, ∀ y ∈ B, X.act Z y ∈ B) : ∀ Z, ∀ y ∈ A ⊔ B, X.act Z y ∈ A ⊔ B := by sorry
