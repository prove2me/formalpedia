-- Prove2me | Theorems.hex_1d.hex_12.Thm_GlobalTheory_PolFan_LinOn_isFine_of_additive
-- name    : GlobalTheory.PolFan.LinOn.isFine_of_additive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:47:18.191487+00:00
-- url     : https://prove2.me/theorems/1d12c9e5-c88b-5273-91c4-3d038eb5134c
-- title:
--   Lin On: is Fine of additive
-- statement:
--   The Lin On construction uses the is Fine of additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L135-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L135-L176

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearOnIsFineOfLinearOnPolarisationBaseFunction
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.LinOn
variable {X : Type} [AddCommGroup X] {m : ℕ}
variable (M : ℕ) {k : ℕ} {s : (Fin k → ℤ) →ₗ[ℤ] X}

theorem GlobalTheory.PolFan.LinOn.isFine_of_additive [Module.Finite ℤ X] {γ : Fin m → LinearMap.BilinForm ℤ X} (h : ∀ i y, 0 ≤ γ i y y)
    (he : (fineMean M).eval X (fun a b => ∑ i, (1 : ℝ) * (γ i a b : ℝ)) = ∑ i, (1 : ℝ) * (fineMean M).evalZ (γ i)) :
    IsFine (M + 1) γ := by sorry
