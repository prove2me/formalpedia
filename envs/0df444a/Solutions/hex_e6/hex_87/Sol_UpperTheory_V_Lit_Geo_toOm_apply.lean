-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.toOm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:59:05.365008+00:00
-- url     : https://prove2.me/submissions/d7493074-41bd-4d2d-beba-91a77938a65d

import Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullDefs
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open scoped ContDiff TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Dr.Geo Γ V S d)
namespace UpperTheory.V.Lit.Geo
theorem _root_.solution {q : ℕ} {z : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)} (h : ∀ s, ContDiffOn ℝ ∞ (z s) G.Y) (s : S) {p : V}
    (hp : p ∈ G.Y) : (toOm G z).1 s p = z s p := by
  rw [toOm, dif_pos h]
  exact Set.indicator_of_mem hp _
end UpperTheory.V.Lit.Geo
