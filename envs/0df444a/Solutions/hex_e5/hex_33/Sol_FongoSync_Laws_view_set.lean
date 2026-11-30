-- Prove2me | solution 1 for FongoSync.Laws.view_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T08:09:18.006708+00:00
-- url     : https://prove2.me/submissions/a6ed8fe7-5b4a-448a-8aef-f1e3ff5b3da5

import Definitions.hex_a9.hex_5b.Def_FongoSync_Examples
import Definitions.hex_ae.hex_71.Def_FongoSync_Model
import Definitions.hex_f2.hex_2c.Def_FongoSync_Run
import Definitions.hex_d4.hex_17.Def_FongoSync_Laws
import Theorems.hex_93.hex_c1.Thm_FongoSync_Full_view_eq_of_mem_iff
import Theorems.hex_a5.hex_f8.Thm_FongoSync_IsCanonical_unique
import Theorems.hex_09.hex_c2.Thm_FongoSync_view_eq_of_mem_iff


set_option autoImplicit false
open FongoSync FongoSync.Laws
open FongoSync
namespace FongoSync.Laws
theorem _root_.solution (sc : Schema) {cs₁ cs₂ : List (Change Value)}
    (same : ∀ c, c ∈ cs₁ ↔ c ∈ cs₂) (unique : ClockDetermines cs₁) :
    view sc cs₁ = view sc cs₂ :=
  view_eq_of_mem_iff sc same unique
end FongoSync.Laws
