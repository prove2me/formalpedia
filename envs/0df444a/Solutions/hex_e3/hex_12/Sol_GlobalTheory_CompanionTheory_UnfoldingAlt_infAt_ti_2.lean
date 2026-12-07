-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UnfoldingAlt.infAt_ti
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:21:54.152405+00:00
-- url     : https://prove2.me/submissions/2ea97357-aac6-42de-95dd-f2399d32ec24

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt
theorem solution {K : Type*} [Field K] [NumberField K] {n : ℕ} (w : InfinitePlace K)
    (g : AdelicGLn.AdelicGL K n) : infAt w (ti g) = ti (infAt w g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
