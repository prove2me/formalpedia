-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.bsD_skoda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:24.334923+00:00
-- url     : https://prove2.me/submissions/e547442e-4ef7-4619-9209-a9bea7e50d1f

import Definitions.hex_18.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepC
import Definitions.hex_27.hex_19.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepD
import Theorems.hex_26.hex_46.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsD_denom
import Theorems.hex_71.hex_81.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsD_hfin
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_a7.hex_cc.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsA_isSecOn_mono
import Theorems.hex_59.hex_79.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsB_holo_ratio
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_L2DbarEstimates_Y_bsB_z_ne
import Theorems.hex_a2.hex_d1.Thm_ReciprocityTheory_L2DbarEstimates_Y_smooth_leviNonneg_frameWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal
noncomputable section
universe u
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} {mu0 : La} {σ : ι → Y → ℂ}
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution (hS : SAll.{u} n) (hLSE : LSEAll.{u} n) (hn : 2 ≤ n) (hD : A.D0 L w w0 s)
    (hF : A.Flat w0 s De) (hX : ∃ i0 : Fin n, MvPolynomial.X i0 ∣ De)
    (hσ : A.IsFrameOn mu0 (A.Mset w0 s De) σ) (hpos : A.Pos (mu0 - A.kap) (fun _ => 0))
    (T' : ℕ) (hT : n + 1 ≤ T') (f : ι → Y → ℂ) (hf : A.IsSec (mu0 + T' • L) f)
    (hint : ∫⁻ y, ENNReal.ofReal (A.nsq (mu0 + T' • L) f y * A.sqn L s y ^ (-((T' : ℝ) - 1 / 2)) *
      A.sqn L w y ^ (-(1 / 2 : ℝ))) ∂A.mu < ⊤) :
    ∃ hh : Fin n → A.Mset w0 s De → ℂ, (∀ k, Holo n (flatStein A hD hF).z (hh k)) ∧
      (∀ x : A.Mset w0 s De, f (A.pick (x : Y)) x /
          (σ (A.pick (x : Y)) x * w0 (A.pick (x : Y)) x ^ T') =
        ∑ k, s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x * hh k x) ∧
      ∫⁻ x, ENNReal.ofReal ((∑ k, ‖hh k x‖ ^ 2) *
          (∑ k, ‖s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x‖ ^ 2) ^ (-((T' : ℝ) - 3 / 2)) *
          Real.exp (-bsPh0 A w w0 s mu0 σ x)) ∂vol n (flatStein A hD hF).z < ⊤ := by
  obtain ⟨hph0s, hph0l⟩ := smooth_leviNonneg_frameWeight A hD hF hLSE hσ hpos
  have hw0M := bsA_isSecOn_mono A hD.isSection_denom (Set.subset_univ (A.Mset w0 s De))
  have hg : ∀ k, Holo n (flatStein A hD hF).z
      (fun x : A.Mset w0 s De => s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x) := fun k =>
    bsB_holo_ratio A hD hF (a := s k) (b := w0) (bsA_isSecOn_mono A (hD.sec_s k) (Set.subset_univ _))
      hw0M fun y hy => hy.1
  have hnz : ∀ x : A.Mset w0 s De, ∃ k, s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x ≠ 0 := by
    intro x
    obtain ⟨i0, hX0⟩ := hX
    exact ⟨i0, bsB_z_ne A x.2 hX0⟩
  have ht : (n : ℝ) - 1 < (T' : ℝ) - 3 / 2 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ T' := by exact_mod_cast hT
    push_cast at this; linarith
  have hFz : Holo n (flatStein A hD hF).z (fun x : A.Mset w0 s De =>
      f (A.pick (x : Y)) x / (σ (A.pick (x : Y)) x * w0 (A.pick (x : Y)) x ^ T')) :=
    bsB_holo_ratio A hD hF (la := mu0 + T' • L) (a := f) (b := fun i y => σ i y * w0 i y ^ T')
      (bsA_isSecOn_mono A hf (Set.subset_univ _))
      (bsD_denom A hD hσ T') fun y hy => mul_ne_zero (hσ.2 y hy) (pow_ne_zero _ hy.1)
  have hfin := bsD_hfin A hD hF hσ hX T' f hf hint
  have hSk : SStatement n (A.Mset w0 s De) := hS (A.Mset w0 s De)
  obtain ⟨hh, h1, h2, h3⟩ := hSk (flatStein A hD hF) n
    (fun k (x : A.Mset w0 s De) => s k (A.pick (x : Y)) x / w0 (A.pick (x : Y)) x)
    (fun x => bsPh0 A w w0 s mu0 σ x) ((T' : ℝ) - 3 / 2)
    (fun x => f (A.pick (x : Y)) x / (σ (A.pick (x : Y)) x * w0 (A.pick (x : Y)) x ^ T'))
    hn hg hnz hph0s hph0l ht hFz hfin
  exact ⟨hh, h1, h2, lt_of_le_of_lt h3 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩
end ReciprocityTheory.L2DbarEstimates.Y
