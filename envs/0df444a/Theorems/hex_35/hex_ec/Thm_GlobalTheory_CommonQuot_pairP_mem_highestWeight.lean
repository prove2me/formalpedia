-- Prove2me | Theorems.hex_35.hex_ec.Thm_GlobalTheory_CommonQuot_pairP_mem_highestWeight
-- name    : GlobalTheory.CommonQuot.pairP_mem_highestWeight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:43:49.537921+00:00
-- url     : https://prove2.me/theorems/35ec9e8d-36a0-5da6-9dd5-ceef4766536e
-- title:
--   Common Quot: pair P mem highest Weight
-- statement:
--   The Common Quot construction uses the pair P mem highest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L382-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L382-L391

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

theorem GlobalTheory.CommonQuot.pairP_mem_highestWeight (M M' : GKMod p q) {Λ : Ix p q → ℚ} {v : M.V} {v' : M'.V}
    (hv : v ∈ hwSub M.act Λ) (hv' : v' ∈ hwSub M'.act Λ) :
    pairP M M' v v' ∈ hwSub (prodMod M M').act Λ := by sorry
