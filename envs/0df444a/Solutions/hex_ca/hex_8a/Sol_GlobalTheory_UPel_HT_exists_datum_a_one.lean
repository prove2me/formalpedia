-- Prove2me | solution 1 for GlobalTheory.UPel.HT.exists_datum_a_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:38:30.521294+00:00
-- url     : https://prove2.me/submissions/0346a3d8-d113-4cb6-98bf-a1678a4aaf9e

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_d0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBotOfIsIntegral
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumAOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct ComplexConjugate
open GlobalTheory.Published.LandherrModel GlobalTheory.UPel.HT.Gauss
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open GaussOne
namespace GlobalTheory.UPel.HT
theorem _root_.solution : ∃ (_ : Fact (Nat.Prime 5)) (D : Datum 5), D.a = 1 ∧ D.n = 1 ∧ D.m = 1 :=
  ⟨fact5', gaussOneDatum, rfl, rfl, rfl⟩
end GlobalTheory.UPel.HT
