-- Prove2me | Theorems.hex_18.hex_2b.Thm_GlobalTheory_DoublingSeries_isBorelSph_norm
-- name    : GlobalTheory.DoublingSeries.isBorelSph_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:39.482576+00:00
-- url     : https://prove2.me/theorems/182b4a6d-f136-5e43-8c83-c795ce206704
-- title:
--   Doubling Series: is Borel Sph norm
-- statement:
--   The Doubling Series construction uses the is Borel Sph norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValue.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValue.lean#L31-L41

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_14.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatFunDifferentiableOn
import Definitions.hex_f4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLeCard
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_5e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SummableNonnegFamilyOfDifferentiableOn
import Definitions.hex_a1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumOfDominatedOfEqNearZero
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.DoublingSeries
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}

theorem GlobalTheory.DoublingSeries.isBorelSph_norm {α β : Fin N → ℂˣ} (hβ : ∀ x, (β x : ℂ) = ((‖(α x : ℂ)‖ : ℝ) : ℂ)) {ψ : GL (Fin N) k → ℂ}
    (h : IsBorelSph k (borelParam (resCard k) α) ψ) :
    IsBorelSph k (borelParam (resCard k) β) fun g => ((‖ψ g‖ : ℝ) : ℂ) := by sorry
