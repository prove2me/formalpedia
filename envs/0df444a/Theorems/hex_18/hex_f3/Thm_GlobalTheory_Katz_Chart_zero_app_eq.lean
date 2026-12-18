-- Prove2me | Theorems.hex_18.hex_f3.Thm_GlobalTheory_Katz_Chart_zero_app_eq
-- name    : GlobalTheory.Katz.Chart.zero_app_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:32:21.927741+00:00
-- url     : https://prove2.me/theorems/18f3a384-f7e1-5601-af5e-0f31581cb32f
-- title:
--   Chart: zero app eq
-- statement:
--   The Chart construction uses the zero app eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMapOfNatMultipleFormalGroupLaw.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMapOfNatMultipleFormalGroupLaw.lean#L13-L19

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPoints
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfNatMultipleFormalGroupLaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.Chart.zero_app_eq {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] (G : PDivGroup p k)
    (n : ℕ) (a : G.A n) :
    (0 : G ⟶ G).app n a = algebraMap k _ (Coalgebra.counit (R := k) a) := by sorry
