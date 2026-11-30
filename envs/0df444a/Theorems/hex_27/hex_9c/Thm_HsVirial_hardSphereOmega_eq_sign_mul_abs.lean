-- Prove2me | Theorems.hex_27.hex_9c.Thm_HsVirial_hardSphereOmega_eq_sign_mul_abs
-- name    : HsVirial.hardSphereOmega_eq_sign_mul_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:43.991121+00:00
-- url     : https://prove2.me/theorems/279c4947-e5ac-566e-bc02-8ed97d400d83
-- title:
--   Hs Virial: hard Sphere Omega eq sign mul abs
-- statement:
--   The Hs Virial construction uses the hard Sphere Omega eq sign mul abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L422-L435
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L422-L435

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereOmega_eq_sign_mul_abs
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) :
    hardSphereOmega r = (-1 : ℝ) ^ (k - 1) * |hardSphereOmega r| := by sorry
