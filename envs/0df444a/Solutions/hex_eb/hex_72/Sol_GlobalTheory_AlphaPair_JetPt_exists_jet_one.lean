-- Prove2me | solution 1 for GlobalTheory.AlphaPair.JetPt.exists_jet_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:30:40.801159+00:00
-- url     : https://prove2.me/submissions/9bebae0d-535b-42fd-a292-876e5f123c42

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetRingHomExistsUniqueSpec
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_4b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFormalChartPointNilpotentCoordinates
import Theorems.hex_af.hex_6b.Thm_GlobalTheory_AlphaPair_JetPt_exists_jet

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.JetPt
variable {V Ω : Type} [CommRing V] [CommRing Ω] (β : V →+* Ω)
variable {β}
namespace GlobalTheory.AlphaPair.JetPt
theorem _root_.solution {d : ℕ} {A : Type} [CommRing A] [Algebra Ω A] (a : Fin d → A)
    (ha : ∀ i, IsNilpotent (a i)) :
    ∃ (m : ℕ) (ψ : Jet V (Fin 1 × Fin d) m →+* A), Compat β ψ ∧ co ψ = a := by
  obtain ⟨m, ψ, h, e⟩ := exists_jet (β := β) (fun q : Fin 1 × Fin d => a q.2) fun q => ha q.2
  exact ⟨m, ψ, h, funext fun j => e (0, j)⟩
end GlobalTheory.AlphaPair.JetPt
