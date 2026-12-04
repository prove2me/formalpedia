-- Prove2me | solution 1 for GlobalTheory.FlagBundle.ProjPts.exists_open_span_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:25:31.319348+00:00
-- url     : https://prove2.me/submissions/951d22da-b7ee-4bf4-a824-d72fa38652b6

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel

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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ProjPts
open GlobalTheory.ZH.RatModel GlobalTheory.Points
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {M : RatModel F Ω} {M' : RatModel F Ω'} {φ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
namespace GlobalTheory.FlagBundle.ProjPts
theorem _root_.solution {J : Type} [Fintype J] (a b : J → J → Ω) {z : M.Z}
    (h : Submodule.span (M.O z) (Set.range a) ≤ Submodule.span (M.O z) (Set.range b)) :
    ∃ V : M.Z.Opens, z ∈ V ∧ ∀ w ∈ V, Submodule.span (M.O w) (Set.range a) ≤ Submodule.span (M.O w) (Set.range b) := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (h (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨⟨⋂ i, ⋂ l, {w | (c i l : Ω) ∈ M.O w}, isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
    M.isOpen_setOf_mem_O _⟩, Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun l => (c i l).2, fun w hw => ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun l => ⟨c i l, Set.mem_iInter.1 (Set.mem_iInter.1 hw i) l⟩, hc i⟩
end GlobalTheory.FlagBundle.ProjPts
