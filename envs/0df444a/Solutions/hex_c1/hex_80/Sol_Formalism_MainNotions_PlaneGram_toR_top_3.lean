-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.toR_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:43:33.688756+00:00
-- url     : https://prove2.me/submissions/c1a30af3-4a7d-445b-9b7a-16c2754f9045

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
theorem solution : toR ⊤ = ⊤ := by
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
  | (try unfold toR; first | rfl | simp_all | ring | omega | grind | aesop)
