-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.conjEmb_eq_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:59.843371+00:00
-- url     : https://prove2.me/submissions/d6091808-d2a6-485f-8f40-841ffec39ccf

import Definitions.hex_61.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmB
import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (τ : E →+* ℂ) : conjEmb τ = ComplexEmbedding.conjugate τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
