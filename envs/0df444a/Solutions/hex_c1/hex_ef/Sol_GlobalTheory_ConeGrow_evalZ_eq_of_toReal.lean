-- Prove2me | solution 1 for GlobalTheory.ConeGrow.evalZ_eq_of_toReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:03:33.846517+00:00
-- url     : https://prove2.me/submissions/9412e863-f82c-4617-a708-49c6707d2924

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctions
import Theorems.hex_4b.hex_f6.Thm_GlobalTheory_PolFan_linearOn_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ConeGrow
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ}
namespace GlobalTheory.ConeGrow
theorem _root_.solution {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : φ.LinearOn γ) {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i) {β : LinearMap.BilinForm ℤ X} (h : toReal β = ∑ i, c i • toReal (γ i)) :
    φ.evalZ β = ∑ i, c i * φ.evalZ (γ i) := by
  rw [← evalR_toReal, h, (linearOn_iff φ γ).1 hγ c hc]
end GlobalTheory.ConeGrow
