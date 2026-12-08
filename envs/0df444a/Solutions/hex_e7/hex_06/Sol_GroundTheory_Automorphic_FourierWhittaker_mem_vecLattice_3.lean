-- Prove2me | solution 3 for GroundTheory.Automorphic.FourierWhittaker.mem_vecLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:30.234432+00:00
-- url     : https://prove2.me/submissions/6e299a2f-06b4-4f28-96c6-37f7c2c50e12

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
theorem solution {x : ι → 𝔸[K]} :
    x ∈ vecLattice K ι ↔ ∃ ξ : ι → K, (fun i => algebraMap K 𝔸[K] (ξ i)) = x := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold algebraMap; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
