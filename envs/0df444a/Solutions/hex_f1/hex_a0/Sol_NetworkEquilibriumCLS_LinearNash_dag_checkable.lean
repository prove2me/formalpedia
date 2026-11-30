-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.dag_checkable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:29:15.329337+00:00
-- url     : https://prove2.me/submissions/ad4c0618-f3dd-42c0-9ca4-bf222c381e0a

import Theorems.hex_98.hex_f0.Thm_NetworkEquilibriumCLS_checkLang_mem_P_of_clib
import Theorems.hex_ae.hex_2c.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_dagCheck_poly
import Theorems.hex_03.hex_e7.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_dagCheck_spec

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem solution (k : ℕ) :
    CookPvsNP.checkLang (fun x y => (bounded dagSearch k).valid x ∧ (bounded dagSearch k).answer x y) ∈
      CookPvsNP.P (Option (Bool ⊕ Bool)) :=
  NetworkEquilibriumCLS.checkLang_mem_P_of_clib _ (fun p => dagCheck k p.1 p.2)
    (dagCheck_poly k) (fun x y => dagCheck_spec k x y)
