-- Prove2me | Theorems.hex_04.hex_72.Thm_PeterfalviProblem_inr_inv_mul_inl_mul_inr
-- name    : PeterfalviProblem.inr_inv_mul_inl_mul_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:28.103067+00:00
-- url     : https://prove2.me/theorems/04729769-409d-45a7-8b13-25e0315d1c73
-- title:
--   Peterfalvi Problem: inr inv mul inl mul inr
-- statement:
--   Conjugation by `u ∈ U` acts on `P` as multiplication by `u⁻¹`:
--   `(inr u)⁻¹ · inl a · inr u = inl (u⁻¹ · a)`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L68-L74
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L68-L74

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
set_option backward.isDefEq.respectTransparency false

theorem PeterfalviProblem.inr_inv_mul_inl_mul_inr (u : normOneUnits p q) (a : GaloisField p q) :
    (SemidirectProduct.inr u : normOneFrobeniusGroup p q)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd a) * SemidirectProduct.inr u
      = SemidirectProduct.inl (Multiplicative.ofAdd
          (((u⁻¹ : (GaloisField p q)ˣ) : GaloisField p q) * a)) := by sorry
