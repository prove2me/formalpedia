-- Prove2me | Theorems.hex_45.hex_97.Thm_GlobalTheory_BaseChars_exists_chars_zmod
-- name    : GlobalTheory.BaseChars.exists_chars_zmod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:16.293537+00:00
-- url     : https://prove2.me/theorems/459761a2-5a82-552e-ade7-0823c1ce8539
-- title:
--   Base Chars: exists chars zmod
-- statement:
--   The Base Chars construction uses the exists chars zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharactersPrescribedValues.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharactersPrescribedValues.lean#L11-L31

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BaseChars

theorem GlobalTheory.BaseChars.exists_chars_zmod {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {z : K} (hz : IsPrimitiveRoot z (p * (p - 1))) :
    ∃ (ψ : AddChar (ZMod p) K) (om : (ZMod p)ˣ →* Kˣ), ψ 1 ≠ 1 ∧ Function.Injective om := by sorry
