-- Prove2me | Theorems.hex_21.hex_8c.Thm_HsVirial_measurable_hardSphereNBCRegion
-- name    : HsVirial.measurable_hardSphereNBCRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:52.625015+00:00
-- url     : https://prove2.me/theorems/218c0678-bb75-5673-9c23-4139abefa22b
-- title:
--   Hs Virial: measurable hard Sphere NBCRegion
-- statement:
--   The Hs Virial construction uses the measurable hard Sphere NBCRegion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L148-L161
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L148-L161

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

theorem HsVirial.measurable_hardSphereNBCRegion {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    MeasurableSet (nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := d)) T) := by sorry
