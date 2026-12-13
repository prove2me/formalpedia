-- Prove2me | solution 2 for ColomboGeneralK2.Odd.prefixOrderEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:39.80301+00:00
-- url     : https://prove2.me/submissions/75fa94a4-2733-4b64-a7c1-4fe5639c0913

import Mathlib
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
theorem solution {a b n : Nat} (e : Fin (a + b) ↪o Fin n)
    (i : Fin a) : prefixOrderEmb e i = e (Fin.castAdd b i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold prefixOrderEmb; try unfold Fin.castAdd; first | rfl | simp_all | ring | omega | grind | aesop)
