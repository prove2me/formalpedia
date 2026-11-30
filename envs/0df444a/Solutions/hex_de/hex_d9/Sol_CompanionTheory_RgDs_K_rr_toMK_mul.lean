-- Prove2me | solution 1 for CompanionTheory.RgDs.K.rr_toMK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:01:27.169094+00:00
-- url     : https://prove2.me/submissions/c00c0a91-9648-42a5-ad84-aba303a2508a

import Definitions.hex_78.hex_d9.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_EquivSection
import Definitions.hex_e8.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_RhoRepresentations_RhoRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.K
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace CompanionTheory.RgDs.K
theorem _root_.solution {ε : Fin n → Bool} (k k' : KG ε) : toMK (k * k') = toMK k * toMK k' := rfl
end CompanionTheory.RgDs.K
