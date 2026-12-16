-- Prove2me | Theorems.hex_37.hex_6b.Thm_GlobalTheory_T_minkowskiWeyl_orthant_cone_integral_constraints
-- name    : GlobalTheory.T.minkowskiWeyl_orthant_cone_integral_constraints
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:16:59.838469+00:00
-- url     : https://prove2.me/theorems/376be5ed-520e-578a-915e-268d1911f4ef
-- title:
--   T: minkowski Weyl orthant cone integral constraints
-- statement:
--   The T construction uses the minkowski Weyl orthant cone integral constraints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraintsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraintsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_e1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraintsStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.minkowskiWeyl_orthant_cone_integral_constraints : ∀ (n : ℕ) (A V : Set (Fin n → ℤ)), A.Finite → ∃ (r : ℕ) (v : Fin r → Fin n → ℕ), (∀ t : Fin n → ℝ, ((∀ i, 0 ≤ t i) ∧ (∀ a ∈ A, ∑ i, (a i : ℝ) * t i ≤ 0) ∧ (∀ b ∈ V, ∑ i, (b i : ℝ) * t i = 0)) ↔ ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ t = ∑ k, c k • fun i => (v k i : ℝ)) ∧ ∀ t : Fin n → ℕ, (∀ a ∈ A, ∑ i, a i * (t i : ℤ) ≤ 0) → (∀ b ∈ V, ∑ i, b i * (t i : ℤ) = 0) → ∃ (k : ℕ) (c : Fin r → ℕ), 0 < k ∧ k • t = ∑ j, c j • v j := by sorry
