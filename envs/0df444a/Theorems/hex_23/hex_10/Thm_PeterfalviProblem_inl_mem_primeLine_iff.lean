-- Prove2me | Theorems.hex_23.hex_10.Thm_PeterfalviProblem_inl_mem_primeLine_iff
-- name    : PeterfalviProblem.inl_mem_primeLine_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:23.355083+00:00
-- url     : https://prove2.me/theorems/23102293-43f6-41fd-a106-a4e60e3f141a
-- title:
--   Peterfalvi Problem: inl mem prime Line iff
-- statement:
--   An element `inl s` of `P` lies in `P₀` exactly when `s` lies in the prime field `𝔽_p`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L45-L54
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L45-L54

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.inl_mem_primeLine_iff (s : GaloisField p q) :
    (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈
        primeLine p q ↔
      ∃ c : ZMod p, algebraMap (ZMod p) (GaloisField p q) c = s := by sorry
