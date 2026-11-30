-- Prove2me | solution 1 for Annulus.band_hole_mass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:22.622717+00:00
-- url     : https://prove2.me/submissions/e439b4f9-55ed-4c70-9feb-601a62b4d8b7

module
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
public import Definitions.hex_e3.hex_a1.Def_PlanksLean_Overlap_Select
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Theorems.hex_55.hex_e2.Thm_Annulus_carrier_band
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_67.hex_5b.Thm_Annulus_le_volume_carrierBand


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} {k l : ι} (hcand : IsCandidate P k l)
    (hnr : ¬ IsRemovable P k l)
    (hmax : ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ⊆ ball 0 1 ∧
      ENNReal.ofReal (83 / 1000 * kRho ^ 2 * |inner ℝ (J (P k).n) (P l).n|) ≤
        volume (carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ∩
          holeS P S) := by
  obtain ⟨σ, hσ, hdiff, hball⟩ := carrier_band P hw0 hw hsep hcand hnr hmax
  refine ⟨σ, hσ, hball, ?_⟩
  set s := |inner ℝ (J (P k).n) (P l).n|
  set Bd := carrierBand (P k) σ (7 / 100 * kRho * s)
  have hρ := kRho_pos
  have hs : 0 ≤ s := abs_nonneg _
  have h1 := le_volume_carrierBand (P k) (h := 7 / 100 * kRho * s) hσ
  have h2 : volume Bd ≤ volume (Bd ∩ holeS P S) + volume (Bd \ holeS P S) :=
    measure_le_inter_add_diff _ _ _
  have h3 : ENNReal.ofReal (83 / 1000 * kRho ^ 2 * s) + ENNReal.ofReal (kTau * (8 * kRho ^ 2 * s))
      ≤ ENNReal.ofReal (6 / 5 * kRho * (7 / 100 * kRho * s)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num [kTau]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    norm_num [kTau]
    nlinarith
  have h4 : ENNReal.ofReal (83 / 1000 * kRho ^ 2 * s) + ENNReal.ofReal (kTau * (8 * kRho ^ 2 * s))
      ≤ volume (Bd ∩ holeS P S) + ENNReal.ofReal (kTau * (8 * kRho ^ 2 * s)) :=
    h3.trans (h1.trans (h2.trans (add_le_add_right hdiff _)))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4
end Annulus
