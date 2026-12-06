-- Prove2me | Theorems.hex_3c.hex_cd.Thm_WeilConjectures_TraceFormula_Univ_finite_H_upCx
-- name    : WeilConjectures.TraceFormula.Univ.finite_H_upCx
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:41:56.149267+00:00
-- url     : https://prove2.me/theorems/3ccdb43d-123d-5751-809a-24a073438c77
-- title:
--   The universe lift of a complex of modules keeps finite cohomology
-- statement:
--   Let $L$ be a cochain complex of $R$-modules and $i\ge 0$. If $H^i(L)$ is finite, then $H^i$ of $L$ viewed as a complex of $\mathrm{ULift}\,R$-modules is finite.
-- source:
--   Elementary (the universe lift of a complex has the same cohomology); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open Matrix TensorProduct
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model
universe u u' v v' w w'

theorem WeilConjectures.TraceFormula.Univ.finite_H_upCx {R : Type} [CommRing R] (L : Cx.{0, w} R) (i : ℕ) (h : Finite (L.H i)) : Finite ((upCx L).H i) := by sorry
