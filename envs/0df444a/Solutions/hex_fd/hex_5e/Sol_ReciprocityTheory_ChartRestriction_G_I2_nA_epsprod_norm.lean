-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.nA_epsprod_norm
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:29:28.979101+00:00
-- url     : https://prove2.me/submissions/58c178cf-5c94-4516-a012-3893cb87eba6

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
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {n : ℕ} {γ : Fin n → Vsp X.dim} (hγ : ∀ k, γ k ∈ X.L) :
    ‖∏ k, (X.eps (γ k) : ℂ)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rcases X.eps_pm (γ k) (hγ k) with h | h <;> simp [h]
end ReciprocityTheory.ChartRestriction.G.I2
