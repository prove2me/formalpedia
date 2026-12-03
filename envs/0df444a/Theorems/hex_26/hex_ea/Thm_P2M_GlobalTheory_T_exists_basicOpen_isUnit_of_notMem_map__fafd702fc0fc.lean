-- Prove2me | Theorems.hex_26.hex_ea.Thm_P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
-- name    : P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:19.876512+00:00
-- url     : https://prove2.me/theorems/26eae876-6548-539d-8401-5136d3d7695a
-- title:
--   P2 M Global Theory T exists basic Open is Unit of not Mem map  fafd702fc0fc: P2 M Global Theory T exists basic Open is Unit of not Mem map  fafd702fc0fc
-- statement:
--   The P2 M Global Theory T exists basic Open is Unit of not Mem map  fafd702fc0fc construction uses the P2 M Global Theory T exists basic Open is Unit of not Mem map  fafd702fc0fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenIsUnitOfNotMemMapStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenIsUnitOfNotMemMapStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMap
import Mathlib
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc : ∀ (S : Type) [CommRing S] (f₀ : S) (q : Ideal S), q.IsPrime → f₀ ∉ q → ∀ (J : Type) [Finite J] (m : J → Localization.Away f₀), (∀ i, m i ∉ Ideal.map (algebraMap S (Localization.Away f₀)) q) → ∃ f : S, f ∉ q ∧ ∃ φ : Localization.Away f₀ →ₐ[S] Localization.Away f, ∀ i, IsUnit (φ (m i)) := by sorry

alias «GlobalTheory».«T».«exists_basicOpen_isUnit_of_notMem_map'» := P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
