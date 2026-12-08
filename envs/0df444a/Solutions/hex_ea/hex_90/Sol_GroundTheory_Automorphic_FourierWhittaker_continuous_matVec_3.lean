-- Prove2me | solution 3 for GroundTheory.Automorphic.FourierWhittaker.continuous_matVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:36.627489+00:00
-- url     : https://prove2.me/submissions/4b3ff130-c498-4fca-b51c-d99c47bba5ad

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
variable [DecidableEq ι]
theorem solution (M : Matrix ι ι K) : Continuous (matVec M) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold matVec; first | fun_prop | continuity | measurability | simp_all | aesop)
