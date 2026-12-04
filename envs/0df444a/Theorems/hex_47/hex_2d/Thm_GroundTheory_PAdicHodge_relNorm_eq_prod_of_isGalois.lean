-- Prove2me | Theorems.hex_47.hex_2d.Thm_GroundTheory_PAdicHodge_relNorm_eq_prod_of_isGalois
-- name    : GroundTheory.PAdicHodge.relNorm_eq_prod_of_isGalois
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:32.296585+00:00
-- url     : https://prove2.me/theorems/472dfa99-b7b2-5a68-bf7c-d5dddd350d2c
-- title:
--   PAdic Hodge: rel Norm eq prod of is Galois
-- statement:
--   The PAdic Hodge construction uses the rel Norm eq prod of is Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L197-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L197-L218

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem GroundTheory.PAdicHodge.relNorm_eq_prod_of_isGalois {E E' : IntermediateField K Ω} (h : E ≤ E') [FiniteDimensional K E']
    [IsGalois K E'] (H : Subgroup Gal(E'/K)) [Fintype H]
    (hH : ∀ g, g ∈ H ↔ ∀ z : E', (z : Ω) ∈ E → (g z : Ω) = z) {y : Ω} (hy : y ∈ E') :
    relNorm h y = ∏ g : H, ((g : Gal(E'/K)) ⟨y, hy⟩ : Ω) := by sorry
