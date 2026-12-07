-- Prove2me | solution 2 for Formalism.L2.SG.NormCut.PsiNatEquivPf.norm_addChar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:36.918744+00:00
-- url     : https://prove2.me/submissions/8469a8f7-5d2a-46f4-86a7-7d11ca7c2b05

import Mathlib
import Definitions.hex_1a.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCore
import Definitions.hex_9b.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormCorePsiNatEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut Formalism.L2.SG.NormCut.PsiNatEquivPf
open Formalism.L2.SG.GGMirabolic
variable {F : Type} [Field F] [Fintype F] {k : ℕ}
theorem solution (ψ₀ : AddChar F ℂ) (a : F) : ‖ψ₀ a‖ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
