-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.nA_epsprod_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:00:13.138037+00:00
-- url     : https://prove2.me/submissions/3508f509-d6ca-468e-b51d-fab243510107

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] (X : PT E)
theorem solution {n : ℕ} (γ : Fin n → Vsp X.dim) :
    (starRingEnd ℂ) (∏ k, (X.eps (γ k) : ℂ)) = ∏ k, (X.eps (γ k) : ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
