-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.EvDeltaPf.sec_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:31:43.358821+00:00
-- url     : https://prove2.me/submissions/c0c0f900-21c6-44ab-b1c8-e0f4eac2fdf3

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
theorem solution {F G : Shv R} (f g : F ⟶ G) (U : Scheme.{0}) (x : Sec F U) : Sec.map (f + g) x = Sec.map f x + Sec.map g x := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
