-- Prove2me | solution 1 for MarkovScattering.FiniteReturn.RootedChain.survival_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:18:54.551169+00:00
-- url     : https://prove2.me/submissions/6bac236e-575c-474d-96d1-b87ebfa4cec6

import Theorems.hex_99.hex_b8.Thm_MarkovScattering_FiniteReturn_hasSum_beforeReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn

set_option autoImplicit false
open Filter Topology
open MarkovScattering.FiniteReturn
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open MarkovScattering.FiniteReturn.RootedChain
variable (M : RootedChain Ω)

theorem solution :
    HasSum (survival M.P M.root) ((∑ x, M.mass x) / M.mass M.root) := by
  have h := hasSum_sum (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
    hasSum_beforeReturn M.root M.mass M.nonneg M.rowSum (fun z => (M.positive z).le)
      (M.positive M.root) M.stationary M.toRoot x)
  change HasSum (fun n => ∑ x, beforeReturn M.P M.root n x) _
  simpa only [div_eq_mul_inv, Finset.sum_mul] using h
