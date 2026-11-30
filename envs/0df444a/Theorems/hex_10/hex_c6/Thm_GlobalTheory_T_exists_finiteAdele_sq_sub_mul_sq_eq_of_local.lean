-- Prove2me | Theorems.hex_10.hex_c6.Thm_GlobalTheory_T_exists_finiteAdele_sq_sub_mul_sq_eq_of_local
-- name    : GlobalTheory.T.exists_finiteAdele_sq_sub_mul_sq_eq_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:20:01.651281+00:00
-- url     : https://prove2.me/theorems/10c6fc36-249f-4c5f-a374-815dafcbc0f2
-- title:
--   T: exists finite Adele sq sub mul sq eq of local
-- statement:
--   The T construction uses the exists finite Adele sq sub mul sq eq of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleSqSubMulSqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleSqSubMulSqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleSqSubMulSq
import Mathlib
import Definitions.hex_8a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleSqSubMulSqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finiteAdele_sq_sub_mul_sq_eq_of_local : ∀ (K : Type) [Field K] [NumberField K] (δ a : K), δ ≠ 0 → a ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K, x ^ 2 - algebraMap K (v.adicCompletion K) δ * y ^ 2 = algebraMap K (v.adicCompletion K) a) → ∃ x y : FiniteAdeleRing (𝓞 K) K, x ^ 2 - algebraMap K (FiniteAdeleRing (𝓞 K) K) δ * y ^ 2 = algebraMap K (FiniteAdeleRing (𝓞 K) K) a := by sorry
