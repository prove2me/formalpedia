-- Prove2me | solution 1 for GlobalTheory.MBLow.muGe_of_muLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:33.010585+00:00
-- url     : https://prove2.me/submissions/ad3a8720-7a47-402d-b8f0-f9b858f477bd

import Mathlib
import Definitions.hex_57.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsThetaMeanSquareNorm_a4389dd56d14ec00
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MuGeOfMuLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel
noncomputable section
open GlobalTheory GlobalTheory.MBLow
namespace GlobalTheory.MBLow
theorem _root_.solution {K : Type} [Field K] [NumberField K] {m : ℕ} {h : HermFam K (Fin m → K)}
    {E : Submodule (𝓞 K) (Fin m → K)} {ν : ℝ} (h₁ : MuLe h E ν) (h₂ : deg h E = m * ν)
    (h₃ : ∀ V : Submodule K (Fin m → K), latRank K (E ⊓ V.restrictScalars (𝓞 K)) = Module.finrank K V) : MuGe h E ν := by
  intro V
  have := h₁ (E ⊓ V.restrictScalars (𝓞 K)) inf_le_left
  rw [h₃] at this
  rw [h₂]
  linarith
end GlobalTheory.MBLow
