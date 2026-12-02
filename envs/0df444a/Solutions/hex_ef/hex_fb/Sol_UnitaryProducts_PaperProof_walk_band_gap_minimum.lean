-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_band_gap_minimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:34:43.393371+00:00
-- url     : https://prove2.me/submissions/14902cb2-509c-434c-960c-6aeac72a274c

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
public import Theorems.hex_a3.hex_a3.Thm_UnitaryProducts_PaperProof_circular_band_gap_pos
public import Theorems.hex_12.hex_25.Thm_UnitaryProducts_PaperProof_walk_band_gap_eq


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) (hu : (walk W 1).1)
    (hgc : ContinuousOn (fun s ↦ spectralWindowGap true (W s) (α s) (β s)) K) :
    let ϑ := sInf ((fun s ↦ spectralWindowGap true (W s) (α s) (β s)) '' K)
    0 < ϑ ∧ ∀ s ∈ K, ϑ ≤ spectralWindowGap true (W s) (α s) (β s) := by
  let g := fun s ↦ spectralWindowGap true (W s) (α s) (β s)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hgc
  have hleast : IsLeast (g '' K) (g s₀) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro y ⟨s, hs, rfl⟩; exact hmin hs⟩
  change 0 < sInf (g '' K) ∧ _
  rw [hleast.csInf_eq]
  refine ⟨?_, fun s hs ↦ hmin hs⟩
  change 0 < spectralWindowGap true (W s₀) (α s₀) (β s₀)
  rw [walk_band_gap_eq W α β hband hu hs₀]
  exact circular_band_gap_pos W α β hband hs₀
end UnitaryProducts.PaperProof
