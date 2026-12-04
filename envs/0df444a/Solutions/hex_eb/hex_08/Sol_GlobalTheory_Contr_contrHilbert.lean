-- Prove2me | solution 1 for GlobalTheory.Contr.contrHilbert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:25.551487+00:00
-- url     : https://prove2.me/submissions/941d2199-2c7a-4939-8eb5-1d9d9766c7d6

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
import Theorems.hex_30.hex_b1.Thm_GlobalTheory_Contr_exists_isContr
import Theorems.hex_4f.hex_9c.Thm_GlobalTheory_Contr_isContr_unique
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ContractionTensorModels_contrProps_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
namespace GlobalTheory.Contr
theorem _root_.solution : ContrHilbert := by
  intro H₁ H₂ FF _ _ _ _ _ _ _ _ _ G₁ G₂ _ _ π₁ π₂ ρ Tm hI hE
  obtain ⟨It, hIt⟩ := exists_isContr hI
  exact ⟨⟨It, hIt, fun It' h' => isContr_unique h' hIt⟩, fun It' h' => contrProps_of hI hE h'⟩
end GlobalTheory.Contr
