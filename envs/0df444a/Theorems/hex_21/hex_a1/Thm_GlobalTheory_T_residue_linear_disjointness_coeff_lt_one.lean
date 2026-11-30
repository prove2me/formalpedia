-- Prove2me | Theorems.hex_21.hex_a1.Thm_GlobalTheory_T_residue_linear_disjointness_coeff_lt_one
-- name    : GlobalTheory.T.residue_linear_disjointness_coeff_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:56:00.785624+00:00
-- url     : https://prove2.me/theorems/21a1fb2a-6a08-50e6-a87d-28f9faf61d98
-- title:
--   T: residue linear disjointness coeff lt one
-- statement:
--   The T construction uses the residue linear disjointness coeff lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueLinearDisjointnessCoeffLtOneStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueLinearDisjointnessCoeffLtOneStatement.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOne
import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residue_linear_disjointness_coeff_lt_one : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (v : Valuation Ω ℝ≥0), (∀ x : Ω, v x ≤ 1 ↔ IsInt p x) → v (p : Ω) < 1 → ∀ (T : GlobalTheory.K5.Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (a : Fin d → Lau p), (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) → v (∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t))) < 1 → ∀ r : ℤ, v (∑ t, e t * zp Ω ((a t).coeff r)) < 1 := by sorry
