-- Prove2me | Theorems.hex_12.hex_70.Thm_P2M_GlobalTheory_BinomRight_add_pow_X__97dbd2502e35
-- name    : P2M_GlobalTheory_BinomRight_add_pow_X__97dbd2502e35
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:25.188002+00:00
-- url     : https://prove2.me/theorems/12707b1c-f73b-53fa-8f5a-17dcbc2606bf
-- title:
--   P2 M Global Theory Binom Right add pow X  97dbd2502e35: P2 M Global Theory Binom Right add pow X  97dbd2502e35
-- statement:
--   The P2 M Global Theory Binom Right add pow X  97dbd2502e35 construction uses the P2 M Global Theory Binom Right add pow X  97dbd2502e35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean#L21-L29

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

theorem P2M_GlobalTheory_BinomRight_add_pow_X__97dbd2502e35 {R σ : Type} [CommRing R] (u v : σ) (k : ℕ) :
    ((X u + X v : MvPowerSeries σ R)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        monomial (Finsupp.single u j + Finsupp.single v (k - j)) (k.choose j : R) := by sorry

alias «GlobalTheory».«BinomRight».«add_pow_X'» := P2M_GlobalTheory_BinomRight_add_pow_X__97dbd2502e35
