-- Prove2me | Theorems.hex_33.hex_75.Thm_GroundTheory_Automorphic_sqNorm_of_quadratic
-- name    : GroundTheory.Automorphic.sqNorm_of_quadratic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:57.878461+00:00
-- url     : https://prove2.me/theorems/33756ca7-baba-57f5-89da-5a3c36ef0f19
-- title:
--   Automorphic: sq Norm of quadratic
-- statement:
--   The Automorphic construction uses the sq Norm of quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L103-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalSplit.lean#L103-L183

import Mathlib
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.LocalField ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

theorem GroundTheory.Automorphic.sqNorm_of_quadratic {F' : Type*} [Field F'] (φ : F →+* F') {e : F}
    (he : ∀ r : F, r ^ 2 ≠ e) {s : F'} (hs : s ^ 2 = φ e) {d β : F} (hd : d ≠ 0)
    (hβ : β ≠ 0) : SqNorm (φ d) (φ β) := by sorry
