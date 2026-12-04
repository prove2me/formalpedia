-- Prove2me | Theorems.hex_16.hex_b5.Thm_GlobalTheory_GraphLocal_MaxGen_tensEquiv_tmul
-- name    : GlobalTheory.GraphLocal.MaxGen.tensEquiv_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:47:24.180479+00:00
-- url     : https://prove2.me/theorems/16b500b4-5b41-5af5-8321-10af164219b2
-- title:
--   Max Gen: tens Equiv tmul
-- statement:
--   The Max Gen construction uses the tens Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L105-L109

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']

theorem GlobalTheory.GraphLocal.MaxGen.tensEquiv_tmul (E : Place (algebraMap ℂ K)) (e : placeAlg E) (b : κ') :
    tensEquiv (placeAlg E) (e ⊗ₜ b) = inl κ' E ⟨e.1, e.2⟩ * inr E b := by sorry
