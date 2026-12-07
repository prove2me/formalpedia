-- Prove2me | solution 2 for PositivityTheory.Rg.Cz.TF.lift_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:42:09.274428+00:00
-- url     : https://prove2.me/submissions/92f52f73-5395-4d2d-a90d-e7c15af4cfad

import Definitions.hex_61.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransFinA
import Definitions.hex_e2.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransFinF
import Definitions.hex_aa.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTransFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.TF
theorem solution {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] {P : Type} (c : ℂ) :
    (lift (algebraMap ℂ (Module.End ℂ M) c) : Module.End ℂ (TV n M P)) = algebraMap ℂ _ c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
