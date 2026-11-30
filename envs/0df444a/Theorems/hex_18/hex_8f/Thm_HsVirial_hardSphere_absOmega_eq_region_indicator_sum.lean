-- Prove2me | Theorems.hex_18.hex_8f.Thm_HsVirial_hardSphere_absOmega_eq_region_indicator_sum
-- name    : HsVirial.hardSphere_absOmega_eq_region_indicator_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:40.314582+00:00
-- url     : https://prove2.me/theorems/188f50b5-6458-56a1-a27a-ba78dd13167c
-- title:
--   Hs Virial: hard Sphere abs Omega eq region indicator sum
-- statement:
--   The Hs Virial construction uses the hard Sphere abs Omega eq region indicator sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L395-L420
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L395-L420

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

theorem HsVirial.hardSphere_absOmega_eq_region_indicator_sum
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) :
    |hardSphereOmega r| =
      ∑ T ∈ treeUniverse (V := Fin k),
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T).indicator
          (fun _ : HardSphereConfiguration k d => (1 : ℝ)) r := by sorry
