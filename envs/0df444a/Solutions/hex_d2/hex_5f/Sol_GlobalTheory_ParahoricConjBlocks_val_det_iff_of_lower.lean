-- Prove2me | solution 1 for GlobalTheory.ParahoricConjBlocks.val_det_iff_of_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:17.398293+00:00
-- url     : https://prove2.me/submissions/1f72bddc-8211-42e8-9360-c7699bda79b7

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_1c.hex_cf.Thm_GlobalTheory_ParahoricConjBlocks_isUnit_det_iff_of_lower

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
theorem _root_.solution {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (y : Matrix (A ⊕ D) (A ⊕ D) k) (hi : ∀ i j, valuation k (y i j) ≤ 1)
    (hl : ∀ i j, valuation k (y (.inr i) (.inl j)) < 1) :
    valuation k y.det = 1 ↔ valuation k y.toBlocks₁₁.det = 1 ∧ valuation k y.toBlocks₂₂.det = 1 := by
  have hI := Valuation.integer.integers (valuation k)
  let N : Matrix (A ⊕ D) (A ⊕ D) 𝒪[k] := fun i j => ⟨y i j, hi i j⟩
  have hN : (algebraMap 𝒪[k] k).mapMatrix N = y := rfl
  have h11 : (algebraMap 𝒪[k] k).mapMatrix N.toBlocks₁₁ = y.toBlocks₁₁ := by ext; rfl
  have h22 : (algebraMap 𝒪[k] k).mapMatrix N.toBlocks₂₂ = y.toBlocks₂₂ := by ext; rfl
  have key := isUnit_det_iff_of_lower N (fun i j => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hI.isUnit_iff_valuation_eq_one]
    exact (hl i j).ne)
  rwa [hI.isUnit_iff_valuation_eq_one, hI.isUnit_iff_valuation_eq_one, hI.isUnit_iff_valuation_eq_one,
    RingHom.map_det, RingHom.map_det, RingHom.map_det, hN, h11, h22] at key
end GlobalTheory.ParahoricConjBlocks
