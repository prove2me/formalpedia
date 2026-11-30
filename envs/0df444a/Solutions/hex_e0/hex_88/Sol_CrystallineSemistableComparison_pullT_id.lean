-- Prove2me | solution 1 for CrystallineSemistableComparison.pullT_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:10.53023+00:00
-- url     : https://prove2.me/submissions/a261c0df-7bc4-4f64-bb35-897507393108

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
import Theorems.hex_a7.hex_02.Thm_CrystallineSemistableComparison_geomMap_eq_id
import Theorems.hex_f3.hex_c1.Thm_CrystallineSemistableComparison_genMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution (M : Model l K) (h : 𝟙 M.X ≫ M.p = M.p) (n : ℕ) : Model.pullT (𝟙 M.X) h n = LinearMap.id := by
  unfold Model.pullT
  rw [geomMap_eq_id _ _ _ (genMap_id M h), CategoryTheory.Functor.map_id]
  exact GlobalTheory.EtC.pullHl_id l _ _ _
end CrystallineSemistableComparison
