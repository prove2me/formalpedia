-- Prove2me | Theorems.hex_24.hex_6d.Thm_GlobalTheory_TwFin_map_nrmG
-- name    : GlobalTheory.TwFin.map_nrmG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:43.521452+00:00
-- url     : https://prove2.me/theorems/246dcf55-4aad-5e61-b425-9b9f02521e7f
-- title:
--   Tw Fin: map nrm G
-- statement:
--   The Tw Fin construction uses the map nrm G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L41-L48

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin

theorem GlobalTheory.TwFin.map_nrmG {H H' : Type} [Group H] [Group H'] (θ : H →* H) (θ' : H' →* H') (f : H →* H')
    (hf : ∀ x, f (θ x) = θ' (f x)) (r : ℕ) (δ : H) : f (nrmG θ r δ) = nrmG θ' r (f δ) := by sorry
