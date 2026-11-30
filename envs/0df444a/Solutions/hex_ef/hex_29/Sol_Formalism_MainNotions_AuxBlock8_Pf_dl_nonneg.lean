-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.dl_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:30:21.978732+00:00
-- url     : https://prove2.me/submissions/93b17bec-1fa7-4a57-ba6e-bfd0e8ee0d69

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (p : ℕ) (hp : p.Prime) (t0 : HH D) :
    0 ≤ dl X K p t0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, -, -⟩ := hK
  have hl := (logb_facts L.sc p hp).2.1
  unfold dl
  have a1 : 0 ≤ K.dl1 * (nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 (by positivity)) (sq_nonneg _)) hl
  have a2 : 0 ≤ K.dl2 * (Nv X p t0 : ℝ) * Real.logb p (2 * L.sc.a) ^ 2 :=
    mul_nonneg (mul_nonneg h2 (by positivity)) (sq_nonneg _)
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
