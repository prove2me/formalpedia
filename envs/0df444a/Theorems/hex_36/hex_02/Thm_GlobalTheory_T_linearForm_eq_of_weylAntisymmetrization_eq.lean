-- Prove2me | Theorems.hex_36.hex_02.Thm_GlobalTheory_T_linearForm_eq_of_weylAntisymmetrization_eq
-- name    : GlobalTheory.T.linearForm_eq_of_weylAntisymmetrization_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:24.215562+00:00
-- url     : https://prove2.me/theorems/36024b46-d8c3-5df4-8be2-a40c14f856dd
-- title:
--   T: linear Form eq of weyl Antisymmetrization eq
-- statement:
--   The T construction uses the linear Form eq of weyl Antisymmetrization eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormEqOfWeylAntisymmetrizationEqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormEqOfWeylAntisymmetrizationEqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormEqOfWeylAntisymmetrizationEq
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_92.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormEqOfWeylAntisymmetrizationEqStatement
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearForm_eq_of_weylAntisymmetrization_eq : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (L : MvPolynomial (Root m) ℝ →ₗ[ℝ] ℝ), (∀ (τ : ι) (a b : Fin (m τ)), (b : ℕ) = a + 1 → ∀ Q, L (rename (Equiv.swap (⟨τ, a⟩ : Root m) ⟨τ, b⟩) Q) = - L Q) → ∀ Q Q' : MvPolynomial (Root m) ℝ, antisymm Q = antisymm Q' → L Q = L Q' := by sorry
