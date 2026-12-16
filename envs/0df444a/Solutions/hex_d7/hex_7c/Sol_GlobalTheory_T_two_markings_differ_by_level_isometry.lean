-- Prove2me | solution 1 for GlobalTheory.T.two_markings_differ_by_level_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:54.219508+00:00
-- url     : https://prove2.me/submissions/4c0b5eb9-541e-489a-9c98-1464b8e0bb61

import Mathlib
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometry
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_18.hex_e0.Thm_GlobalTheory_ShFam_Hor_TwoMarkings_per_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (σ : c.F →+* ℂ) (g : ℕ) (e : Fin g ≃ Letter Dw) (Fu : Fam Xo c σ e) (a : CxFr Z σ), (∀ i j Q Q', Per Fu a i Q → Per Fu a j Q' → i = j) ∧ ∀ i Q Q', Per Fu a i Q → Per Fu a i Q' → ∃ gm : (Fu.Di i).La ≃ₗ[𝓞 E] (Fu.Di i).La, IsIsom (Fu.Di i) gm ∧ IsLev l (Fu.Di i) gm ∧ ∀ v, Q' (gm v) = Q v := by
  first | exact @GlobalTheory.ShFam.Hor.TwoMarkings.per_unique | exact GlobalTheory.ShFam.Hor.TwoMarkings.per_unique | (intros; apply GlobalTheory.ShFam.Hor.TwoMarkings.per_unique <;> assumption)
end _root_.GlobalTheory.T
