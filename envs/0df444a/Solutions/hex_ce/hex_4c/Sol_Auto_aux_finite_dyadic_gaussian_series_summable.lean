-- Prove2me | solution 1 for Auto.aux_finite_dyadic_gaussian_series_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:13.143122+00:00
-- url     : https://prove2.me/submissions/c922601e-7f10-4083-a82a-e49d566fadcb

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_5f.hex_98.Thm_Auto_aux_dyadic_gaussian_pair_summable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by
  classical
  let F : ℕ → (Fin 2 → ℕ) → ℝ := fun b m =>
    aux_gaussianDominationWeight m *
      aux_dominatingGaussianTerm
        (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v
  have hF (b : ℕ) (hb : b ∈ B) : Summable (F b) := by
    simpa [F] using aux_dyadic_gaussian_pair_summable (p b) (hp b hb) (u b) j v
  have hsum (s : Finset ℕ) (hs : ∀ b ∈ s, Summable (F b)) :
      Summable (fun m => ∑ b ∈ s, F b m) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hs b (Finset.mem_insert_self b s)).add
        (ih (fun c hc => hs c (Finset.mem_insert_of_mem hc)))
  have hmain := hsum B hF
  convert hmain using 1
  funext m
  dsimp [F]
  rw [Finset.mul_sum]
end Auto
