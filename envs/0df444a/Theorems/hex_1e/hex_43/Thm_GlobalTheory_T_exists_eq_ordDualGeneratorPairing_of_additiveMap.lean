-- Prove2me | Theorems.hex_1e.hex_43.Thm_GlobalTheory_T_exists_eq_ordDualGeneratorPairing_of_additiveMap
-- name    : GlobalTheory.T.exists_eq_ordDualGeneratorPairing_of_additiveMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:47:11.751482+00:00
-- url     : https://prove2.me/theorems/1e43091f-f05c-5597-8400-2ae1ac8599fd
-- title:
--   T: exists eq ord Dual Generator Pairing of additive Map
-- statement:
--   The T construction uses the exists eq ord Dual Generator Pairing of additive Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMapStatement.lean#L8-L9

import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMap
import Mathlib
import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_34.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMapStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix

theorem GlobalTheory.T.exists_eq_ordDualGeneratorPairing_of_additiveMap : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (n : ℕ) (φ : Qn c n →+ ZMod (l ^ n)), ∃ b : Qn c n, ∀ a : Qn c n, φ a = GlobalTheory.Ord2.SelPerp.tbA c n (a * b) := by sorry
