-- Prove2me | solution 1 for Freiman.lower_entry_aux_domain
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T13:05:10.530468+00:00
-- url     : https://prove2.me/submissions/77530435-ba4b-490c-b11b-4437172edaad

import Theorems.hex_fd.hex_71.Thm_Freiman_lower_initial_period_ratio
import Theorems.hex_c5.hex_d5.Thm_Freiman_lower_entry_domain_transfer
import Theorems.hex_31.hex_19.Thm_Freiman_lower_initial_matrix_bottom
import Theorems.hex_6d.hex_be.Thm_Freiman_lower_entry_aux_matrix
import Theorems.hex_ab.hex_64.Thm_Freiman_lower_initial_period_matrix
import Theorems.hex_e6.hex_a9.Thm_Freiman_lower_initial_period_positive
import Theorems.hex_f6.hex_49.Thm_Freiman_lower_entry_domain_matrix_aux
import Theorems.hex_0c.hex_4e.Thm_Freiman_lower_entry_domain_normalizes
import Theorems.hex_49.hex_aa.Thm_Freiman_lower_initial_word_fraction
import Definitions.hex_72.hex_33.Def_Freiman_lowerInitialEntry
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem solution (n k p : ℕ) : lowerEntryDomain (lowerNormalize (lowerFamilyPair .auxB n k p)) := by
  have hx := lower_initial_period_ratio (n+1)
  have hd := lower_entry_domain_transfer lower_initial_matrix_bottom _ _
    (lower_entry_aux_matrix lower_initial_period_matrix lower_initial_period_positive n k p)
    (lower_entry_domain_matrix_aux _ ⟨hx.1,hx.2.2⟩)
  have hn := lower_entry_domain_normalizes lower_initial_word_fraction lower_initial_matrix_bottom _ hd
  simpa only [hn] using hd
