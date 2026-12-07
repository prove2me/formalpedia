-- Prove2me | solution 2 for GlobalTheory.CharBlock.coeff_mvExp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:12:09.419558+00:00
-- url     : https://prove2.me/submissions/369cee32-fcea-4195-9fe2-64b68b5c368d

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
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
open Classical
open GlobalTheory GlobalTheory.CharBlock
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
variable {C : Type} [Field C]
theorem solution {σ : Type} (h : MvPowerSeries σ C) (m : σ →₀ ℕ) :
    coeff m (mvExp h) = ∑ k ∈ Finset.range (m.degree + 1), coeff m (h ^ k) / (k.factorial : C) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
