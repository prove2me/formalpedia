-- Prove2me | solution 1 for ThreeSum.WeightedGlobalBank.nearWords_card_gibbs_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:25:00.487725+00:00
-- url     : https://prove2.me/submissions/343a1b2a-bc67-4bd6-930f-f26e9ec21891

import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Theorems.hex_ed.hex_58.Thm_ThreeSum_TernaryBankEnumeration_codes_length_gibbs
import Theorems.hex_4f.hex_b7.Thm_ThreeSum_TernaryNearBankEnumeration_codes_length_eq_nearWords_card
import Theorems.hex_8b.hex_09.Thm_ThreeSum_TernaryNearBankEnumeration_codes_length_gibbs
import Theorems.hex_2e.hex_7f.Thm_ThreeSum_WeightedBankEnumeration_codes_length_gibbs
import Theorems.hex_a2.hex_c2.Thm_ThreeSum_WeightedFrozenQueryCost_polynomial_product_counts
import Theorems.hex_91.hex_88.Thm_ThreeSum_WeightedNearBankEnumeration_codes_length_eq_nearWords_card
import Theorems.hex_7b.hex_4e.Thm_ThreeSum_WeightedNearBankEnumeration_codes_length_gibbs


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalBank
open TernaryJointType
namespace ThreeSum.WeightedGlobalBank
theorem _root_.solution {N : ℕ} (Q : TritWord N) (D : ℕ)
    (z : ℝ) (hz : 0≤z) (hz1 : z≤1) :
    (nearWords Q D).card*z^D≤(1+z^512)^digitCount Q 1*(1+z^513+z^1025)^digitCount Q 2 := by
  have h := WeightedNearBankEnumeration.codes_length_gibbs Q D z hz hz1
  rwa [WeightedNearBankEnumeration.codes_length_eq_nearWords_card,
    WeightedFrozenQueryCost.polynomial_product_counts] at h
end ThreeSum.WeightedGlobalBank
