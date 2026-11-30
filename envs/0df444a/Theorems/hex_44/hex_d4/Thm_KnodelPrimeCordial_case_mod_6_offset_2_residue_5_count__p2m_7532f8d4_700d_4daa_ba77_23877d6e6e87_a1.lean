-- Prove2me | Theorems.hex_44.hex_d4.Thm_KnodelPrimeCordial_case_mod_6_offset_2_residue_5_count__p2m_7532f8d4_700d_4daa_ba77_23877d6e6e87_a1
-- name    : KnodelPrimeCordial.case_mod_6_offset_2_residue_5_count__p2m_7532f8d4_700d_4daa_ba77_23877d6e6e87_a1
-- status  : Proved
-- author  : @parclytaxel
-- created : 2026-11-16T11:31:47.826205+00:00
-- url     : https://prove2.me/theorems/44d4bacb-229b-4cd5-be6a-4744e1588199
-- title:
--   Offset-two coprimality count in residue class five
-- statement:
--   Every class-five index is nonwrapped, and the endpoint labels are consecutive, so all `n / 12` indices contribute.
-- source:
--   Haque, Khanam, Shahriar, Prime cordial labeling of Knödel graph, manuscript (2026) (held version, sha256 366502170d8d7c65ccc2fcc6f5373dac872d6efdc838ba9e671eb578e4c08c60), Lemma 2.3, p.3 (PDF p.3); proof pp.4–6

import Mathlib
import Definitions.hex_f7.hex_44.Def_KnodelPrimeCordial_IsPrimeCordialLabeling
import Definitions.hex_d8.hex_f0.Def_KnodelPrimeCordial_knodel
import Definitions.hex_d1.hex_2b.Def_KnodelPrimeCordial_labelF

theorem KnodelPrimeCordial.case_mod_6_offset_2_residue_5_count__p2m_7532f8d4_700d_4daa_ba77_23877d6e6e87_a1
    (n : ℕ) (hn : Even n) (h10 : 10 ≤ n) (hmod : n % 12 = 6) :
    (Finset.univ.filter fun j : Fin (n / 2) =>
      j.val % 6 = 5 ∧
      Nat.Coprime
        (KnodelPrimeCordial.labelF (2 * j.val))
        (KnodelPrimeCordial.labelF
          ((2 * ((j.val + 2 ^ 2 - 1) % (n / 2)) + n - 1) % n))).card = n / 12 := by sorry
