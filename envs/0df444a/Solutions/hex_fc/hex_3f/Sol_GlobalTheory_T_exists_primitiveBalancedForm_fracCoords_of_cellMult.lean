-- Prove2me | solution 1 for GlobalTheory.T.exists_primitiveBalancedForm_fracCoords_of_cellMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:38.84971+00:00
-- url     : https://prove2.me/submissions/de420dda-5d35-4770-b873-6ea5857e556f

import Mathlib
import Definitions.hex_f1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMult
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimitiveBalancedFormFracCoordsOfCellMultStatement
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_PolFan_CentreChoice_exists_isPrim_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) (M : ℕ) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] {m : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X), IsMultCell bar φ M δ → 2 ≤ M →
  ∃ (v : LinearMap.BilinForm ℤ X) (hv : v ∈ balForms bar X), IsPrim bar (⟨v, hv⟩ : balForms bar X) ∧ (∀ y, 0 ≤ v y y) ∧
    ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i ∧ t i < 1) ∧ toReal v = ∑ i, t i • toReal (δ i) := by
  first | exact @GlobalTheory.PolFan.CentreChoice.exists_isPrim_frac | exact GlobalTheory.PolFan.CentreChoice.exists_isPrim_frac | (intros; apply GlobalTheory.PolFan.CentreChoice.exists_isPrim_frac <;> assumption)
end _root_.GlobalTheory.T
