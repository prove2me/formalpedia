-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.lin_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:34.144556+00:00
-- url     : https://prove2.me/submissions/62093fdd-eb5b-4076-bbc3-e639ac65e4f0

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {K : Type} [CommRing K]
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution {Hr X O : Type*} [AddCommGroup Hr] [Module K Hr] [AddCommGroup X] [Module K X] [AddCommGroup O] [Module K O]
    (i : Hr →ₗ[K] X) (e : O →ₗ[K] X) (N : Submodule K O) (he : Function.Bijective e)
    (hr : ∀ ω, e ω ∈ LinearMap.range i ↔ ω ∈ N) : ∃ g : Hr →ₗ[K] N, ∀ y, e (g y) = i y := by
  let E := LinearEquiv.ofBijective e he
  refine ⟨((E.symm : X →ₗ[K] O).comp i).codRestrict N fun y => (hr _).1 ?_, fun y => ?_⟩
  · refine ⟨y, ?_⟩
    exact (E.apply_symm_apply (i y)).symm
  · exact E.apply_symm_apply (i y)
end GlobalTheory.CompanionTheory.RelKill
