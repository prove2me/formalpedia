-- Prove2me | solution 1 for GlobalTheory.SiegelTransposeInverse.epsD_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:29:22.307753+00:00
-- url     : https://prove2.me/submissions/deb31375-0e29-4d60-91f3-25cdc90afc1a

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SiegelTransposeInverse
open GlobalTheory.Doubling
open GlobalTheory.DiagThetaRule
theorem solution {D : D7} (S : HSp D) : epsD S * epsD S = 1 := by
  have h : epsPair S * epsPair S = 1 := by
    simp [epsPair, Prod.ext_iff]
  apply Subtype.ext
  show blkGL finSumFinEquiv (epsPair S) * blkGL finSumFinEquiv (epsPair S) = 1
  rw [← map_mul, h, map_one]
