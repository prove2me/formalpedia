-- Prove2me | Theorems.hex_46.hex_f7.Thm_Abuhlail2026_lemma_2_13_3
-- name    : Abuhlail2026.lemma_2_13_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:56:42.229866+00:00
-- url     : https://prove2.me/theorems/46f77a16-dfd8-5afb-9235-4b791691e00e
-- title:
--   Lemma 2.13 (3)
-- statement:
--   For ideals $A,B$: $\overline{\overline A\,\overline B}=\overline{AB}$.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Lemma 2.13

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem lemma_2_13_3 {S : Type*} (R : Demiring S) (A B : Set S) (hA : R.IsIdeal A)
    (hB : R.IsIdeal B) :
    R.subClosure (R.prod (R.subClosure A) (R.subClosure B)) = R.subClosure (R.prod A B) := by sorry

end Abuhlail2026
