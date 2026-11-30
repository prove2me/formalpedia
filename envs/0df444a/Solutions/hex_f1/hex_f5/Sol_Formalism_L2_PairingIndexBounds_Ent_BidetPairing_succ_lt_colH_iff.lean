-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.succ_lt_colH_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:11.154292+00:00
-- url     : https://prove2.me/submissions/4c10b907-245d-4274-bcfb-2bfc4e12867a

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_61.hex_b5.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_lt_colH_iff
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {ν : Fin n → ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution (hν : Antitone ν) (k : ℕ) (s : Fin n) : s.val + 1 < colH ν k ↔ k < nuNext ν s := by
  unfold nuNext
  split_ifs with h
  · exact lt_colH_iff hν k ⟨s.val + 1, h⟩
  · have := colH_le ν k
    constructor
    · intro h'; omega
    · intro h'; omega
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
