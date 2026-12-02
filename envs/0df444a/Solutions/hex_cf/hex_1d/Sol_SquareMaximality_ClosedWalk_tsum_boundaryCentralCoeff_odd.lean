-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tsum_boundaryCentralCoeff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:36.454971+00:00
-- url     : https://prove2.me/submissions/28fbada1-3d60-4add-91c4-ef288c9f0ad1

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_00.hex_c7.Thm_SquareMaximality_ClosedWalk_summable_boundaryCentralCoeff
import Theorems.hex_91.hex_4b.Thm_SquareMaximality_ClosedWalk_centralLogGenerating_eq_closedForm
import Theorems.hex_4f.hex_3b.Thm_SquareMaximality_ClosedWalk_tsum_boundaryCentralCoeff
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma summable_signedBoundaryCentralCoeff : Summable signedBoundaryCentralCoeff := by
  apply summable_boundaryCentralCoeff.norm.of_norm_bounded
  intro n
  simp [signedBoundaryCentralCoeff]
private lemma centralLogGenerating_neg_eq_mul_signed_tsum (t : ℝ) :
    centralLogGenerating (-t) =
      t * ∑' n : ℕ, signedBoundaryCentralCoeff n * t ^ n := by
  rw [centralLogGenerating, ← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp [signedBoundaryCentralCoeff]
  rw [neg_pow, pow_succ]
  ring
private theorem tsum_signedBoundaryCentralCoeff :
    (∑' n : ℕ, signedBoundaryCentralCoeff n) = centralLogClosedForm (-1) := by
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    summable_signedBoundaryCentralCoeff.hasSum.tendsto_sum_nat
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left inf_le_left
  have hgen : Tendsto (fun t : ℝ ↦ centralLogGenerating (-t)) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, signedBoundaryCentralCoeff n)) := by
    have hmul := hid.mul habel
    have heq : (fun t : ℝ ↦ t * ∑' n : ℕ, signedBoundaryCentralCoeff n * t ^ n) =ᶠ[𝓝[<] 1]
        (fun t : ℝ ↦ centralLogGenerating (-t)) := by
      filter_upwards with t
      exact (centralLogGenerating_neg_eq_mul_signed_tsum t).symm
    simpa only [one_mul] using hmul.congr' heq
  have hopen : (fun t : ℝ ↦ centralLogGenerating (-t)) =ᶠ[𝓝[<] 1]
      (fun t : ℝ ↦ centralLogClosedForm (-t)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    apply centralLogGenerating_eq_closedForm
    rw [abs_neg]
    exact abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
  have hclosed : Tendsto (fun t : ℝ ↦ centralLogClosedForm (-t)) (𝓝[<] 1)
      (𝓝 (centralLogClosedForm (-1))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ centralLogClosedForm (-t)) 1 := by
      unfold centralLogClosedForm
      fun_prop (disch := positivity)
    exact hc.tendsto.mono_left inf_le_left
  exact tendsto_nhds_unique (hgen.congr' hopen) hclosed
private lemma signedBoundaryCentralCoeff_even (n : ℕ) :
    signedBoundaryCentralCoeff (2 * n) = -boundaryCentralCoeff (2 * n) := by
  simp [signedBoundaryCentralCoeff, pow_succ]
private lemma signedBoundaryCentralCoeff_odd (n : ℕ) :
    signedBoundaryCentralCoeff (2 * n + 1) = boundaryCentralCoeff (2 * n + 1) := by
  simp [signedBoundaryCentralCoeff, pow_succ]
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∑' n : ℕ, boundaryCentralCoeff (2 * n + 1)) =
      (centralLogClosedForm 1 + centralLogClosedForm (-1)) / 2 := by
  have he : Summable (fun n : ℕ ↦ boundaryCentralCoeff (2 * n)) :=
    summable_boundaryCentralCoeff.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable (fun n : ℕ ↦ boundaryCentralCoeff (2 * n + 1)) :=
    summable_boundaryCentralCoeff.comp_injective (fun _ _ h ↦ by omega)
  have hse : Summable (fun n : ℕ ↦ signedBoundaryCentralCoeff (2 * n)) :=
    summable_signedBoundaryCentralCoeff.comp_injective (fun _ _ h ↦ by omega)
  have hso : Summable (fun n : ℕ ↦ signedBoundaryCentralCoeff (2 * n + 1)) :=
    summable_signedBoundaryCentralCoeff.comp_injective (fun _ _ h ↦ by omega)
  have htotal := tsum_even_add_odd he ho
  rw [tsum_boundaryCentralCoeff] at htotal
  have hsigned := tsum_even_add_odd hse hso
  have hseval : (∑' n : ℕ, signedBoundaryCentralCoeff (2 * n)) =
      -∑' n : ℕ, boundaryCentralCoeff (2 * n) := by
    calc
      (∑' n : ℕ, signedBoundaryCentralCoeff (2 * n)) =
          ∑' n : ℕ, -boundaryCentralCoeff (2 * n) :=
            tsum_congr signedBoundaryCentralCoeff_even
      _ = -∑' n : ℕ, boundaryCentralCoeff (2 * n) := tsum_neg
  have hsoval : (∑' n : ℕ, signedBoundaryCentralCoeff (2 * n + 1)) =
      ∑' n : ℕ, boundaryCentralCoeff (2 * n + 1) :=
    tsum_congr signedBoundaryCentralCoeff_odd
  rw [hseval, hsoval, tsum_signedBoundaryCentralCoeff] at hsigned
  linarith
end SquareMaximality.ClosedWalk
