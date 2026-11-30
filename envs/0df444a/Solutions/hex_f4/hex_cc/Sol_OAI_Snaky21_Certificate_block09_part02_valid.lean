-- Prove2me | solution 1 for OAI.Snaky21.Certificate.block09_part02_valid
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-10-09T06:46:45.679163+00:00
-- url     : https://prove2.me/submissions/d9eb0304-54df-40bf-bf1f-0500329f5702

import Theorems.hex_b7.hex_30.Thm_OAI_Snaky21_Certificate_block09_part02_group00_valid
import Theorems.hex_9b.hex_f4.Thm_OAI_Snaky21_Certificate_block09_part02_group01_valid
import Theorems.hex_35.hex_5b.Thm_OAI_Snaky21_Certificate_block09_part02_group02_valid
import Theorems.hex_73.hex_29.Thm_OAI_Snaky21_Certificate_block09_part02_group03_valid
import Definitions.hex_29.hex_13.Def_Snaky21Data09
import Theorems.hex_1c.hex_00.Thm_OAI_Snaky21_claim_calculus
import Theorems.hex_89.hex_27.Thm_OAI_Snaky21_Certificate_block08_valid
import Theorems.hex_4a.hex_70.Thm_OAI_Snaky21_Certificate_block09_part01_valid
open OAI.Snaky21 OAI.SnakyPrototype OAI.Snaky21.Certificate

theorem solution : Valid card_608 ∧ Valid card_609 ∧ Valid card_610 ∧ Valid card_611 ∧ Valid card_612 ∧ Valid card_613 ∧ Valid card_614 ∧ Valid card_615 ∧ Valid card_616 ∧ Valid card_617 ∧ Valid card_618 ∧ Valid card_619 ∧ Valid card_620 ∧ Valid card_621 ∧ Valid card_622 ∧ Valid card_623 ∧ True :=
  ⟨block09_part02_group00_valid.1, block09_part02_group00_valid.2.1, block09_part02_group00_valid.2.2.1, block09_part02_group00_valid.2.2.2.1, block09_part02_group01_valid.1, block09_part02_group01_valid.2.1, block09_part02_group01_valid.2.2.1, block09_part02_group01_valid.2.2.2.1, block09_part02_group02_valid.1, block09_part02_group02_valid.2.1, block09_part02_group02_valid.2.2.1, block09_part02_group02_valid.2.2.2.1, block09_part02_group03_valid.1, block09_part02_group03_valid.2.1, block09_part02_group03_valid.2.2.1, block09_part02_group03_valid.2.2.2.1, True.intro⟩
