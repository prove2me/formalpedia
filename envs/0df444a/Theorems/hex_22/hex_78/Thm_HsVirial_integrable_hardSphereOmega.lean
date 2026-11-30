-- Prove2me | Theorems.hex_22.hex_78.Thm_HsVirial_integrable_hardSphereOmega
-- name    : HsVirial.integrable_hardSphereOmega
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:30.164588+00:00
-- url     : https://prove2.me/theorems/22788ad1-6a7f-546c-845d-9eebc409b216
-- title:
--   Hs Virial: integrable hard Sphere Omega
-- statement:
--   The Hs Virial construction uses the integrable hard Sphere Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L355-L376
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L355-L376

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

theorem HsVirial.integrable_hardSphereOmega {k d : Nat} [NeZero k] :
    Integrable (hardSphereOmega (k := k) (d := d))
      (volume : Measure (HardSphereConfiguration k d)) := by sorry
