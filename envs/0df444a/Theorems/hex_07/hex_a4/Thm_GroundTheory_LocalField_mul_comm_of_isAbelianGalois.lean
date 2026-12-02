-- Prove2me | Theorems.hex_07.hex_a4.Thm_GroundTheory_LocalField_mul_comm_of_isAbelianGalois
-- name    : GroundTheory.LocalField.mul_comm_of_isAbelianGalois
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:22:29.995515+00:00
-- url     : https://prove2.me/theorems/07a4c78e-5942-5fe1-9e73-58cb7f1150ae
-- title:
--   Local Field: mul comm of is Abelian Galois
-- statement:
--   The Local Field construction uses the mul comm of is Abelian Galois property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/KroneckerWeber.lean#L19-L21

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem GroundTheory.LocalField.mul_comm_of_isAbelianGalois (L : IntermediateField K Ω) [IsAbelianGalois K L]
    (σ τ : L ≃ₐ[K] L) : σ * τ = τ * σ := by sorry
