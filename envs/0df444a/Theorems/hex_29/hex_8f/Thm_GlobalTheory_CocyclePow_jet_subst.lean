-- Prove2me | Theorems.hex_29.hex_8f.Thm_GlobalTheory_CocyclePow_jet_subst
-- name    : GlobalTheory.CocyclePow.jet_subst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:32:03.999223+00:00
-- url     : https://prove2.me/theorems/298f6e86-67f4-417d-bb18-d8d86402297d
-- title:
--   Cocycle Pow: jet subst
-- statement:
--   The Cocycle Pow construction uses the jet subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L170-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L170-L231

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowVal GlobalTheory.RowVal.EndCalc ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
open GlobalTheory GlobalTheory.CocyclePow
open MvPowerSeries
variable {C : Type} [Field C]
open scoped MvPowerSeries.WithPiTopology

theorem GlobalTheory.CocyclePow.jet_subst {ρ κ β τ : Type} [Finite ρ] [Finite κ] [Finite β] [Finite τ] {j0 : κ → ρ} {j1 : β → ρ}
    (hj : Function.Bijective (Sum.elim j0 j1)) {γ : κ → PowerSeries C}
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) {a : β → MvPowerSeries τ C} (ha : ∀ b, constantCoeff (a b) = 0)
    {s : ρ → MvPowerSeries (Option τ) C} (hs : ∀ r, constantCoeff (s r) = 0)
    (s0 : ∀ i, s (j0 i) = CurveJet.inT τ (γ i)) (s1 : ∀ b, s (j1 b) = rename some (a b)) (n : ℕ)
    (P : MvPowerSeries ρ C) :
    PowerSeries.coeff n (optionEquivLeft τ C (subst s P)) = subst a (slice j0 j1 γ n P) := by sorry
