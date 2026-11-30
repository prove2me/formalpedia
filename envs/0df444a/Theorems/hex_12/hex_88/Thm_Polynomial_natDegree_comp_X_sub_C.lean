-- Prove2me | Theorems.hex_12.hex_88.Thm_Polynomial_natDegree_comp_X_sub_C
-- name    : Polynomial.natDegree_comp_X_sub_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:28.420895+00:00
-- url     : https://prove2.me/theorems/1288f4ba-5ef0-5758-908c-3a17267122bb
-- title:
--   Polynomial: nat Degree comp X sub C
-- statement:
--   Blueprint A04′ (polynomial lemmas): shifting the variable preserves the degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L110-L111
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/PolyAsymptotics.lean#L110-L111

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
variable [IsDomain R]

theorem Polynomial.natDegree_comp_X_sub_C (p : R[X]) (e : R) : (p.comp (X - C e)).natDegree = p.natDegree := by sorry
