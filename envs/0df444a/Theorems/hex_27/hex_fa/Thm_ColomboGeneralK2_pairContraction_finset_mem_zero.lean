-- Prove2me | Theorems.hex_27.hex_fa.Thm_ColomboGeneralK2_pairContraction_finset_mem_zero
-- name    : ColomboGeneralK2.pairContraction_finset_mem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:02.958571+00:00
-- url     : https://prove2.me/theorems/27fa6843-d328-5c48-b6c5-c4d9c51601ac
-- title:
--   Colombo General K2: pair Contraction finset mem zero
-- statement:
--   The Colombo General K2 construction uses the pair Contraction finset mem zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L320-L339
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L320-L339

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.pairContraction_finset_mem_zero {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (S : Finset I) (hs : S.card = n) {t : I} (ht : t ∈ S) :
    (∑ k : Fin (2 * n + 1),
      (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
        selectedPairDetFinset (eraseFirstPartnerRows Z k) S) = 0 := by sorry
