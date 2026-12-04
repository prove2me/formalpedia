-- Prove2me | Theorems.hex_31.hex_05.Thm_GlobalTheory_BinomRight_coeff_prod_pow_second_add_third_threeGroups
-- name    : GlobalTheory.BinomRight.coeff_prod_pow_second_add_third_threeGroups
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:41.864859+00:00
-- url     : https://prove2.me/theorems/3105eb27-0dc5-508b-9d8a-e6f4947f2510
-- title:
--   Binom Right: coeff prod pow second add third three Groups
-- statement:
--   The Binom Right construction uses the coeff prod pow second add third three Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L105-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L105-L130

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.BinomRight

theorem GlobalTheory.BinomRight.coeff_prod_pow_second_add_third_threeGroups {R : Type} [CommRing R] {d : ℕ} (α : Fin d ⊕ Fin d →₀ ℕ)
    (a b e : Fin d →₀ ℕ) :
    coeff (Finsupp.sumElim a (Finsupp.sumElim b e))
        (α.prod fun s k => (Sum.elim x1
          (fun i => (x2 i + x3 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) s) ^ k) =
      if α = Finsupp.sumElim a (b + e) then (∏ i, ((b + e) i).choose (b i) : R) else 0 := by sorry
