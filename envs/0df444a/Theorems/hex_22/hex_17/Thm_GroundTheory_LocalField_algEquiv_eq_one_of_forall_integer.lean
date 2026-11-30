-- Prove2me | Theorems.hex_22.hex_17.Thm_GroundTheory_LocalField_algEquiv_eq_one_of_forall_integer
-- name    : GroundTheory.LocalField.algEquiv_eq_one_of_forall_integer
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:59:10.1948+00:00
-- url     : https://prove2.me/theorems/22175d8f-e1d7-4e7d-a29d-9f5ad28e244d
-- title:
--   Local Field: alg Equiv eq one of forall integer
-- statement:
--   The Local Field construction uses the alg Equiv eq one of forall integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Ramification.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Ramification.lean#L31-L43

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_fa.hex_1f.Def_GroundTheory_LocalFields_Ramification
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {K L}

theorem GroundTheory.LocalField.algEquiv_eq_one_of_forall_integer {σ : L ≃ₐ[K] L}
    (h : ∀ x : 𝒪[L], integerAlgEquiv K L σ x = x) : σ = 1 := by sorry
