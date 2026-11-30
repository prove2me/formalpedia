-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.Cpt.intC_single
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:32:11.987531+00:00
-- url     : https://prove2.me/submissions/0e4c344c-0b92-403c-a849-ab1c2675e0a3

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
set_option maxHeartbeats 1000000

section
open PI.IwaMeasEx.Wau IsDedekindDomain NumberField
open scoped TensorProduct
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
open PI.IwaMeasEx.Wau.Cpt
variable (I : AutInst)
theorem _root_.solution (D1 : ℕ) (h1 : IntC (bs I) (D1 • (1 : I.E ⊗[I.F] Af I.F))) (j : Fin I.n) :
    ∀ i, IntC (bs I) ((Pi.single j (D1 • (1 : I.E ⊗[I.F] Af I.F)) : Fin I.n → I.E ⊗[I.F] Af I.F) i)  := by
  intro i k v
  by_cases h : i = j
  · subst h
    rw [Pi.single_eq_same]
    exact h1 k v
  · rw [Pi.single_eq_of_ne h, map_zero]
    exact zero_mem _

