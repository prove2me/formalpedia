-- Prove2me | Theorems.hex_16.hex_b6.Thm_GlobalTheory_CocyclePow_ext_cont
-- name    : GlobalTheory.CocyclePow.ext_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:20.700477+00:00
-- url     : https://prove2.me/theorems/16b63937-139d-5706-9248-7e23df23e04f
-- title:
--   Cocycle Pow: ext cont
-- statement:
--   The Cocycle Pow construction uses the ext cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal.lean#L116-L126

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_da.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivCoeffOptionEquivLeft
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Definitions.hex_68.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupCocycleLthPowerCoboundaryModMaximal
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

theorem GlobalTheory.CocyclePow.ext_cont [UniformSpace C] [DiscreteUniformity C] {σ : Type} (L M : MvPowerSeries σ C → C)
    (hL : Continuous L) (hM : Continuous M) (aL : ∀ f g, L (f + g) = L f + L g) (aM : ∀ f g, M (f + g) = M f + M g)
    (h : ∀ e c, L (monomial e c) = M (monomial e c)) (f : MvPowerSeries σ C) : L f = M f := by sorry
