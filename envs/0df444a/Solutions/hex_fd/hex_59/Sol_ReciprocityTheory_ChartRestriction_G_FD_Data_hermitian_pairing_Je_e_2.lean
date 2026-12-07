-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.FD.Data.hermitian_pairing_Je_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:52.393578+00:00
-- url     : https://prove2.me/submissions/cd0728ef-d995-44c2-826a-2c40d686ad2e

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD.Data
variable {r : ℕ} (X : Data E r)
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)
variable {x τ e}
theorem solution : hermC τ.1 X.Gm (X.Jp x τ e) e = X.d2q x τ e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
