-- Prove2me | solution 3 for PI.VolStabW.FFHS.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:11.154009+00:00
-- url     : https://prove2.me/submissions/e6bffe41-0fa9-4ba2-b92f-2fb7b9ee4226

import Mathlib
import Definitions.hex_89.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFF
import Definitions.hex_6e.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFFHS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW PI.VolStabW.FFHS
open Module
variable {K : Type} [Field K] {σ : K →+* K}
variable {V : Type} [AddCommGroup V] [Module K V] {h : V → V → K}
theorem solution (hs : IsSq σ h) (e w : V) : w ∈ perp hs e ↔ h e w = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold perp; first | tauto | simp_all | grind | aesop)
