-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GodementFE.continuous_slice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:33.202911+00:00
-- url     : https://prove2.me/submissions/b27c792b-76a2-4208-8c62-c73f469349ac

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
theorem solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x : ℂ) :
    Continuous fun u : ℂ => f ![x, u] := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
