-- Prove2me | solution 2 for Formalism.L2.SG.Pf.AllRowsGA.conjA_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:30.53342+00:00
-- url     : https://prove2.me/submissions/c6cf868a-aab7-4874-926e-ce69d05f46c2

import Mathlib
import Definitions.hex_4f.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsGA
variable {G : Type} [Group G] [Fintype G]
theorem solution (a : MonoidAlgebra ℂ G) (g : G) : (conjA a).coeff g = star (a.coeff g⁻¹) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
