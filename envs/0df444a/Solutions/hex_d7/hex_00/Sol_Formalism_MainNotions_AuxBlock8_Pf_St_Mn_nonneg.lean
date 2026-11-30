-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.Mn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:58.094257+00:00
-- url     : https://prove2.me/submissions/e143c0f0-7f16-41f7-8c05-a7f555be933e

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_e2.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_fill_ge_one
import Theorems.hex_e2.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_a_bounds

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) (P : ParameterChoice' D L) {a b : HH D → ℤ} (hW : InWin L a b) {p : ℕ}
    (j : ℕ) {s : HH D} (hs : s ∈ D.host.TT) : 0 ≤ Mn X a b p j s := by
  obtain ⟨h1, _, _⟩ := a_bounds P hW hs
  obtain ⟨_, _, _, hc, _⟩ := base P
  unfold Mn
  apply tsum_nonneg
  intro e
  split_ifs
  · exact le_min (div_nonneg (by linarith) (by positivity))
      (by have := fill_ge_one X P hW j (partner D p s e); linarith)
  · exact le_rfl
end Formalism.MainNotions.AuxBlock8.Pf.St
