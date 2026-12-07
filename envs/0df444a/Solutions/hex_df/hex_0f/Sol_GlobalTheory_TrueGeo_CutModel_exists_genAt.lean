-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.exists_genAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:48:46.941581+00:00
-- url     : https://prove2.me/submissions/07bf8b30-39c8-4e5b-905a-d0a5b741d1b9

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_TrueGeo_CutModel_genAt_iff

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
omit [NumberField F]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution {Δ : Y.Dv} (h : Y.bpf Δ (Set.range w)) (x : Y.X) : ∃ k, GenAt Y w x k := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h.2 x
  exact ⟨j, (genAt_iff Y w h x j).2 hj⟩
end GlobalTheory.TrueGeo.CutModel
