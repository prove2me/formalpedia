-- Prove2me | Theorems.hex_38.hex_c1.Thm_DiscreteGroups_sglob_LConvKM_norm_diag
-- name    : DiscreteGroups.sglob.LConvKM.norm_diag
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:44:50.035249+00:00
-- url     : https://prove2.me/theorems/38c15ed7-5506-4151-9d61-929ce7abd150
-- title:
--   LConv KM: norm diag
-- statement:
--   The LConv KM construction uses the norm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKMCore.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKMCore.lean#L35-L39

import Mathlib
import Definitions.hex_ac.hex_5e.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKMCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKM
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)

theorem DiscreteGroups.sglob.LConvKM.norm_diag (herm : ∀ x y, (starRingEnd ℂ) (B x y) = B y x) (psd : ∀ x, 0 ≤ (B x x).re) (x : M) :
    ‖B x x‖ = (B x x).re := by sorry
