-- Prove2me | Theorems.hex_38.hex_10.Thm_GlobalTheory_KerRangeCount_card_above_eq_zero
-- name    : GlobalTheory.KerRangeCount.card_above_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:22.807337+00:00
-- url     : https://prove2.me/theorems/3810bd47-b14b-5ec1-aace-abc801c77467
-- title:
--   Ker Range Count: card above eq zero
-- statement:
--   The Ker Range Count construction uses the card above eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L223-L227

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem GlobalTheory.KerRangeCount.card_above_eq_zero (A : Submodule k V) {j : ℕ} (hj : j < Module.finrank k A) :
    Nat.card {W : Submodule k V // Module.finrank k W = j ∧ A ≤ W} = 0 := by sorry
