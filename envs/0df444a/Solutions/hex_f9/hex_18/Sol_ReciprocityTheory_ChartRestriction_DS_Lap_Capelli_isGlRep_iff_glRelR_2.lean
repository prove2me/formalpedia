-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.isGlRep_iff_glRelR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:53.023665+00:00
-- url     : https://prove2.me/submissions/1380ce4a-236a-4db6-a274-9ff51ffdc8e2

import Mathlib
import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_f7.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliCentralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
universe u v w
theorem solution {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (E : Fin n → Fin n → Module.End ℂ M) : IsGlRep E ↔ GlRelR E := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
