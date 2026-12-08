-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.KerFc.innerSmulRightR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:38.46587+00:00
-- url     : https://prove2.me/submissions/fb30020b-ccf1-4ea3-be49-1b8da0191fda

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_f6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
theorem solution {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e x : V) :
    innerSmulRightR e x = (innerSL ℂ x).smulRight e := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold innerSmulRightR; try unfold innerSL; try unfold smulRight; first | rfl | simp_all | ring | omega | grind | aesop)
