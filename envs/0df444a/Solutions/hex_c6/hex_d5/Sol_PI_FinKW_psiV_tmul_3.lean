-- Prove2me | solution 3 for PI.FinKW.psiV_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:20.880953+00:00
-- url     : https://prove2.me/submissions/2d7a3ad1-489d-4d90-ad7b-3e031df69e61

import Mathlib
import Definitions.hex_e5.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_MemLocFrom
import Definitions.hex_3e.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FinKW
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.S (AutInst)
theorem solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) (x : I.E) (a : Formalism.MainNotions.S.Af I.F) :
    psiV I v (x ⊗ₜ[I.F] a) = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV I.F v a ⊗ₜ[I.F] x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold psiV; try unfold I.F; try unfold Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV; first | rfl | ring | abel | norm_num | simp_all | grind)
