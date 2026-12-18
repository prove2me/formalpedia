-- Prove2me | Theorems.hex_2d.hex_65.Thm_GlobalTheory_T_exists_free_submodule_finite_index_numberField
-- name    : GlobalTheory.T.exists_free_submodule_finite_index_numberField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:54:41.764777+00:00
-- url     : https://prove2.me/theorems/2d65ce5e-4e69-5f7b-be2b-4e4454e352c8
-- title:
--   T: exists free submodule finite index number Field
-- statement:
--   The T construction uses the exists free submodule finite index number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeSubmoduleFiniteIndexNumberFieldStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeSubmoduleFiniteIndexNumberFieldStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeSubmoduleFiniteIndexNumberField
import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeSubmoduleFiniteIndexNumberFieldStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_free_submodule_finite_index_numberField : ∀ {E : Type} [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X], ∃ (f : (Fin (Module.finrank (𝓞 E) X) → 𝓞 E) →ₗ[𝓞 E] X) (m : ℕ), 0 < m ∧ Function.Injective f ∧ ∀ x : X, m • x ∈ LinearMap.range f := by sorry
