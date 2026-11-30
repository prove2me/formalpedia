-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.mem_KO_val_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:04.09419+00:00
-- url     : https://prove2.me/submissions/b03a86b2-5157-4cea-89ba-ab9b410b41df

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ParahoricConjBlocks
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (y : Matrix n n k) :
    y ∈ Units.val '' (KO k n : Set (GL n k)) ↔ (∀ i j, valuation k (y i j) ≤ 1) ∧ valuation k y.det = 1 := by
  have hI := Valuation.integer.integers (valuation k)
  constructor
  · rintro ⟨g, ⟨u, rfl⟩, rfl⟩
    refine ⟨fun i j => (u.val i j).2, ?_⟩
    show valuation k ((algebraMap 𝒪[k] k).mapMatrix u.val).det = 1
    rw [← RingHom.map_det, ← hI.isUnit_iff_valuation_eq_one]
    exact (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
  · rintro ⟨h1, h2⟩
    let N : Matrix n n 𝒪[k] := fun i j => ⟨y i j, h1 i j⟩
    have hN : (algebraMap 𝒪[k] k).mapMatrix N = y := rfl
    have hu : IsUnit N := by
      rw [Matrix.isUnit_iff_isUnit_det, hI.isUnit_iff_valuation_eq_one, RingHom.map_det, hN]
      exact h2
    exact ⟨Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) hu.unit, ⟨hu.unit, rfl⟩, hN⟩
end GlobalTheory.ParahoricConjBlocks
