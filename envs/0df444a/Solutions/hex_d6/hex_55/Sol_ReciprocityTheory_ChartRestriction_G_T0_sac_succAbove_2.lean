-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.T0.sac_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:29:07.332366+00:00
-- url     : https://prove2.me/submissions/a7eb97f7-7354-4e12-b577-1845d4655136

import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial
theorem solution {β : Type*} {n : ℕ} (i : Fin (n + 1)) (x : β) (p : Fin n → β) (k : Fin n) :
    Fin.succAboveCases (α := fun _ => β) i x p (i.succAbove k) = p k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
