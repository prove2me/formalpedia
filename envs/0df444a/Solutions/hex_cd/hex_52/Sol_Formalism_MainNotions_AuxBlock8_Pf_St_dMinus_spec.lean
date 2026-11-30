-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.dMinus_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:30:44.83798+00:00
-- url     : https://prove2.me/submissions/c0768ca1-43bf-43d0-933b-3616f1f5f879

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral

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
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (y : Fin n') (hd : dMinus TT y ≠ 0) :
    0 < dMinus TT y ∧ dMinus TT y ≤ n' ∧ posAdd y (n' - dMinus TT y) ∈ TT ∧
      IsTypeV (posAdd y (n' - dMinus TT y)) := by
  classical
  unfold dMinus at hd ⊢
  split_ifs at hd ⊢ with h
  · exact Nat.find_spec h
  · exact absurd rfl hd
end Formalism.MainNotions.AuxBlock8.Pf.St
