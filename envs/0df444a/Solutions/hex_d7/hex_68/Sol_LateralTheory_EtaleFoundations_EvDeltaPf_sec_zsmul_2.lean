-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.EvDeltaPf.sec_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:22.43967+00:00
-- url     : https://prove2.me/submissions/e89b1f7c-637f-4b8d-8e00-6c2eaecc8707

import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvDeltaPf
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (f : F ⟶ G) (c : ℤ) (U : Scheme.{0}) (x : Sec F U) : Sec.map (c • f) x = c • Sec.map f x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
