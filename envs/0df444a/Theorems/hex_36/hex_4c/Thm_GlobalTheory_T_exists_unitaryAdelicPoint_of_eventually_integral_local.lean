-- Prove2me | Theorems.hex_36.hex_4c.Thm_GlobalTheory_T_exists_unitaryAdelicPoint_of_eventually_integral_local
-- name    : GlobalTheory.T.exists_unitaryAdelicPoint_of_eventually_integral_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:15:16.952318+00:00
-- url     : https://prove2.me/theorems/364ca5a8-8236-5636-97d8-93fef6d03b25
-- title:
--   T: exists unitary Adelic Point of eventually integral local
-- statement:
--   The T construction uses the exists unitary Adelic Point of eventually integral local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLoca
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unitaryAdelicPoint_of_eventually_integral_local : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (h : ∀ v : AwayP p, Gv G v), (∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), h v ∈ IntV G v) → ∃ g : G.GAf, ∀ v, piV G v g = h v := by sorry
