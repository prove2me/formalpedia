-- Prove2me | solution 1 for mme_stothers_phi233_exact_component_product_restrict_outer_address_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-02T23:26:05.465776+00:00
-- url     : https://prove2.me/submissions/8cfc2596-93fe-4600-89df-633c6b0ab70e

import Mathlib.Tactic
import Definitions.hex_30.hex_7d.Def_mme_induced_word_zeroing
import Definitions.hex_68.hex_3e.Def_mme_stothers_phi233_exact_label
import Theorems.hex_40.hex_fb.Thm_mme_stothers_phi233_exact_profile_fine_factorization
import Theorems.hex_e9.hex_99.Thm_mme_stothers_phi233_exact_fine_word_restrict_outer_address_block

open MME

universe u

set_option autoImplicit false
set_option warningAsError true

theorem solution
    {K : Type u} [Field K] (q : ℕ)
    {N alpha beta gamma delta : ℕ}
    (address : MME.StothersFourth.Phi233.ExactProfileAddress
      N alpha beta gamma delta) :
    TensorObj.Restrict
      (TensorObj.kronFin 10 (fun r ↦
        (MME.StothersFourth.Phi233.componentObj K q r).kronPow
          (MME.StothersFourth.Phi233.profileMultiplicity
            alpha beta gamma delta r)))
      (gradedAddressBlock
        (MME.StothersFourth.Phi233.outerGrading K q) address.1.1) := by
  exact TensorObj.Restrict.trans
    (mme_stothers_phi233_exact_profile_fine_factorization
      (K := K) q address)
    (mme_stothers_phi233_exact_fine_word_restrict_outer_address_block
      (K := K) q address)
