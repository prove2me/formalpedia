-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RSPlane.measurable_entry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:29:21.049745+00:00
-- url     : https://prove2.me/submissions/773752c6-28e5-4889-8795-d19bee4bcfb1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]
theorem solution (i j : Fin 2) :
    Measurable fun κ : integralGL F 2 => (κ.1 : Matrix (Fin 2) (Fin 2) F) i j := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
