-- Prove2me | solution 2 for DiscreteGroups.sglob.DzFp.invT_invT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:49.086561+00:00
-- url     : https://prove2.me/submissions/16cbc944-59f4-43b8-aa4b-ce474caf820d

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
theorem solution {n : ℕ} (y : GL (Fin n) R) : GlobalTheory.CuspRep.invT n R (GlobalTheory.CuspRep.invT n R y) = y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
