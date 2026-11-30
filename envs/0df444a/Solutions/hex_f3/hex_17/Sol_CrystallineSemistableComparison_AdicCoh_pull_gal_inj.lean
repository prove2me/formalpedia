-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.pull_gal_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:03.516919+00:00
-- url     : https://prove2.me/submissions/856a8f6e-f152-4a59-b116-97639ead8684

import Mathlib
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight
import Definitions.hex_df.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowMonoTors
import Definitions.hex_45.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TmulEqSmulToV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (M : Model l K) (n : ℤ) (τ : PadicAlgCl l ≃ₐ[K] PadicAlgCl l) (x : Hl l M.spc n 0)
    (h : pullHl l (sch.map (GlobalTheory.Et.galMap (PadicAlgCl l) M.q τ)) n 0 x = 0) : x = 0 := by
  have e := congrArg (pullHl l (sch.map (GlobalTheory.Et.galMap (PadicAlgCl l) M.q τ⁻¹)) n 0) h
  rw [← LinearMap.comp_apply, ← pullHl_comp, ← Functor.map_comp, ← galMap_mul, inv_mul_cancel, galMap_one,
    CategoryTheory.Functor.map_id, pullHl_id, map_zero] at e
  exact e
end CrystallineSemistableComparison.AdicCoh
