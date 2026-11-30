-- Prove2me | Theorems.hex_22.hex_d3.Thm_GlobalTheory_T_uniformisedOneFormEvaluation_linear_pullback
-- name    : GlobalTheory.T.uniformisedOneFormEvaluation_linear_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:34.722211+00:00
-- url     : https://prove2.me/theorems/22d3a405-f91e-52a9-9350-1998f3b02128
-- title:
--   T: uniformised One Form Evaluation linear pullback
-- statement:
--   The T construction uses the uniformised One Form Evaluation linear pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationLinearPullbackStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationLinearPullbackStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullback
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullbackStatement
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformisedOneFormEvaluation_linear_pullback : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ (A' : Over (Sp ℂ)) [GrpObj A'] (g' : ℕ) (L' : LB A'.left) (u' : HolUnif A' L' g') (φ : A' ⟶ A) (M : (Fin g' → ℂ) →L[ℂ] (Fin g → ℂ)) (h : φ.left ≫ str A = str A' ≫ spMap (RingHom.id ℂ)), (∀ w, u.ex (M w) = u'.ex w ≫ φ) → ∀ (p : Pair φ.left), ∀ z ∈ pre u'.ex p.1.1.1, M z ∈ pre u.ex p.1.2.1 ∧ (∀ b, val u'.ex p.1.1.1 (secPull (str A) (str A') p b) z = val u.ex p.1.2.1 b (M z)) ∧ ∀ ξ, evForm u'.ex p.1.1.1 z ((semiHom_secPull h p).m1 ξ) = (evForm u.ex p.1.2.1 (M z) ξ).comp M := by sorry
