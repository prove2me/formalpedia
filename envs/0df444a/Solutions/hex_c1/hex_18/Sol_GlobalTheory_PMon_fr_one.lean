-- Prove2me | solution 1 for GlobalTheory.PMon.fr_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:14:47.039944+00:00
-- url     : https://prove2.me/submissions/b0e5ce54-cdf4-4b10-a6d9-1c21b85c689c

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)
theorem solution (c : ↥(MaximalUnramifiedExtension l)) : fr l 1 c = frobUr l c := by
  show (frobUr l ^ 1) c = frobUr l c
  rw [pow_one]
