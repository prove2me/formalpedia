-- Prove2me | solution 1 for ColomboGeneralK2.Odd.det_columns_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:21.60947+00:00
-- url     : https://prove2.me/submissions/c7ab5204-dcbb-4512-b167-3d1eadfbd1da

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
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → n → Real → Real)
    (hf : ∀ i j, Integrable (f i j)) :
    Integrable
      (fun z : n → Real ↦ Matrix.det (fun i j ↦ f i j (z j)))
      (Measure.pi fun _ : n ↦ (volume : Measure Real)) := by
  classical
  have hdet : (fun z : n → Real ↦ Matrix.det (fun i j ↦ f i j (z j))) =
      fun z : n → Real ↦ ∑ σ : Equiv.Perm n, ((σ.sign : Int) : Real) * ∏ j, f (σ j) j (z j) := by
    funext z
    exact Matrix.det_apply' _
  rw [hdet]
  apply integrable_finsetSum Finset.univ
  intro σ hσ
  exact (Integrable.fintype_prod (fun j ↦ hf (σ j) j)).const_mul
    ((σ.sign : Int) : Real)
end ColomboGeneralK2.Odd
