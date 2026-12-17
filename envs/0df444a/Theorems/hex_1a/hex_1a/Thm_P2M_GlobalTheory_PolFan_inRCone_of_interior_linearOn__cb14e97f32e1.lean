-- Prove2me | Theorems.hex_1a.hex_1a.Thm_P2M_GlobalTheory_PolFan_inRCone_of_interior_linearOn__cb14e97f32e1
-- name    : P2M_GlobalTheory_PolFan_inRCone_of_interior_linearOn__cb14e97f32e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:25.210642+00:00
-- url     : https://prove2.me/theorems/1a1ad1b7-d32e-569c-867f-58719ef75f83
-- title:
--   P2 M Global Theory Pol Fan in RCone of interior linear On  cb14e97f32e1: P2 M Global Theory Pol Fan in RCone of interior linear On  cb14e97f32e1
-- statement:
--   The P2 M Global Theory Pol Fan in RCone of interior linear On  cb14e97f32e1 construction uses the P2 M Global Theory Pol Fan in RCone of interior linear On  cb14e97f32e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfLinearPieceThroughCellPoint.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeCellOfLinearPieceThroughCellPoint.lean#L55-L62

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_c4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfLinearPieceThroughCellPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem P2M_GlobalTheory_PolFan_inRCone_of_interior_linearOn__cb14e97f32e1 : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] {m k : ℕ}
  (γ : Fin m → LinearMap.BilinForm ℤ X) (γ' : Fin k → LinearMap.BilinForm ℤ X), IsCell bar φ γ → (∀ i, γ' i ∈ balForms bar X) →
  (∀ i y, 0 ≤ γ' i y y) → φ.LinearOn γ' →
  ∀ (β : LinearMap.BilinForm ℤ X) (a : Fin m → ℝ) (b : Fin k → ℝ), (∀ j, 0 ≤ a j) → (∀ i, 0 < b i) →
    toReal β = ∑ j, a j • toReal (γ j) → toReal β = ∑ i, b i • toReal (γ' i) → ∀ i, InRCone γ (γ' i) := by sorry

alias «GlobalTheory».«PolFan».«inRCone_of_interior_linearOn'» := P2M_GlobalTheory_PolFan_inRCone_of_interior_linearOn__cb14e97f32e1
