-- Prove2me | solution 1 for GlobalTheory.T.compatibleFormsCochains_eq_deRhamCochains_smoothLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:44:28.825603+00:00
-- url     : https://prove2.me/submissions/63553ddd-0c7e-45ce-971a-c41626daa3b3

import Mathlib
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLifStatement
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_96.hex_39.Thm_GlobalTheory_PDForm_lift_res_bij
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (D : Data) (Λ : Lift D), (∀ k, ∃! w, Λ.Res1 k w) ∧ (∀ w, ∃! k, Λ.Res1 k w) ∧ ∀ k w, Λ.Res1 k w → (k ∈ ((KK D.κ D.t).res Λ.L).Z1 ↔ w ∈ cechDeRhamTotalCocyclesOne (OAff D.s)) ∧ ((∃ g, ((KK D.κ D.t).res Λ.L).D0 g = k) ↔ ∃ g, dTot0 (OAff D.s) g = w)) ∧ ∀ (D : Data) (Λ : Lift D), (∀ k, ∃! w, Λ.Res2 k w) ∧ (∀ w, ∃! k, Λ.Res2 k w) ∧ ∀ k w, Λ.Res2 k w → (k ∈ ((KK D.κ D.t).res Λ.L).Z2 ↔ w ∈ cechDeRhamTotalCocyclesTwo (OAff D.s)) ∧ ((∃ g, ((KK D.κ D.t).res Λ.L).D1 g = k) ↔ ∃ g, dTot1 (OAff D.s) g = w) := by
  first | exact @GlobalTheory.PDForm.lift_res_bij | exact GlobalTheory.PDForm.lift_res_bij | (intros; apply GlobalTheory.PDForm.lift_res_bij <;> assumption)
end _root_.GlobalTheory.T
