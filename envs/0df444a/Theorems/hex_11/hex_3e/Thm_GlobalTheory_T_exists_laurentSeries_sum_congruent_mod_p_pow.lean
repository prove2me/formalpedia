-- Prove2me | Theorems.hex_11.hex_3e.Thm_GlobalTheory_T_exists_laurentSeries_sum_congruent_mod_p_pow
-- name    : GlobalTheory.T.exists_laurentSeries_sum_congruent_mod_p_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:43:55.406553+00:00
-- url     : https://prove2.me/theorems/113e3220-80b2-5498-b5f5-46e06e2c6093
-- title:
--   T: exists laurent Series sum congruent mod p pow
-- statement:
--   The T construction uses the exists laurent Series sum congruent mod p pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLaurentSeriesSumCongruentModPPowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLaurentSeriesSumCongruentModPPowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLaurentSeriesSumCongruentModPPow
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLaurentSeriesSumCongruentModPPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_laurentSeries_sum_congruent_mod_p_pow : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (T : Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (b : Fin d → O0 p), (∀ t, IsInt p (e t)) → ∀ K : ℕ, ∃ a : Fin d → Lau p, Cong p K (∑ t, e t * ψ (b t)) (∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t))) := by sorry
