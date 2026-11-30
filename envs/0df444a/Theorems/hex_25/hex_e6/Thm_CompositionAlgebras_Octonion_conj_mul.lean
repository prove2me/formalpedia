-- Prove2me | Theorems.hex_25.hex_e6.Thm_CompositionAlgebras_Octonion_conj_mul
-- name    : CompositionAlgebras.Octonion.conj_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:48.779342+00:00
-- url     : https://prove2.me/theorems/25e68804-09bc-5649-834e-36f42f091a30
-- title:
--   Octonion: conj mul
-- statement:
--   Conjugation is an anti-involution: (ab)* = b* a*.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L195-L197
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L195-L197

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem CompositionAlgebras.Octonion.conj_mul (a b : Octonion) :
    conj (mul a b) = mul (conj b) (conj a) := by sorry

alias «Octonion».«conj_mul» := CompositionAlgebras.Octonion.conj_mul
