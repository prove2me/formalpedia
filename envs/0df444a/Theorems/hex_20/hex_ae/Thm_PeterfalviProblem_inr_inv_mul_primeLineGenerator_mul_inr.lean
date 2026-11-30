-- Prove2me | Theorems.hex_20.hex_ae.Thm_PeterfalviProblem_inr_inv_mul_primeLineGenerator_mul_inr
-- name    : PeterfalviProblem.inr_inv_mul_primeLineGenerator_mul_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:34.612535+00:00
-- url     : https://prove2.me/theorems/20aed20a-1c2a-48e9-aacf-67baabff331b
-- title:
--   Peterfalvi Problem: inr inv mul prime Line Generator mul inr
-- statement:
--   Conjugating `x = inl 1` by `u ∈ U` gives `inl u⁻¹`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L77-L82
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L77-L82

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.inr_inv_mul_primeLineGenerator_mul_inr (u : normOneUnits p q) :
    (SemidirectProduct.inr u : normOneFrobeniusGroup p q)⁻¹ *
        primeLineGenerator p q * SemidirectProduct.inr u
      = SemidirectProduct.inl (Multiplicative.ofAdd
          (((u⁻¹ : (GaloisField p q)ˣ) : GaloisField p q))) := by sorry
