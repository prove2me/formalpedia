-- Prove2me | solution 1 for GlobalTheory.BiextInhab.even_val_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:23.402972+00:00
-- url     : https://prove2.me/submissions/2cdcc7ee-f4bb-4ab8-8d1b-123037596c3d

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_4b.hex_80.Thm_GlobalTheory_BiextInhab_val_sub_two_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
omit hl
namespace GlobalTheory.BiextInhab
theorem _root_.solution (hd : Even d) (s : ZMod d) : Even (s - 2).val ↔ Even s.val := by
  have := (val_sub_two_mod s).of_dvd hd.two_dvd
  unfold Nat.ModEq at this
  rw [Nat.even_iff, Nat.even_iff]
  omega
end GlobalTheory.BiextInhab
