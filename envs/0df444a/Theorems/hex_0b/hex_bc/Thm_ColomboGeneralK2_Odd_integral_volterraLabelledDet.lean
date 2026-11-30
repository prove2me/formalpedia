-- Prove2me | Theorems.hex_0b.hex_bc.Thm_ColomboGeneralK2_Odd_integral_volterraLabelledDet
-- name    : ColomboGeneralK2.Odd.integral_volterraLabelledDet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:19.510351+00:00
-- url     : https://prove2.me/theorems/0bbc4673-7239-4f92-92d6-719b2656c908
-- title:
--   Odd: integral volterra Labelled Det
-- statement:
--   Full labelled column integration.  Each of the `2m` columns contributes
--   one factor `(q+1)⁻¹`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L404-L414
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L404-L414

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.integral_volterraLabelledDet {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    (∫ z : (Fin m ⊕ Fin m) → Real,
        Matrix.det (fun i j ↦ volterraColumnKernel q x s u i j (z j))
        ∂(Measure.pi fun _ : Fin m ⊕ Fin m ↦ (volume : Measure Real))) =
      ((q + 1 : Real)⁻¹) ^ (2 * m) * splitDet (q + 1) x s u := by sorry
