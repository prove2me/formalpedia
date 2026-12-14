-- Prove2me | solution 1 for Kakeya.planar_kakeya_hausdorff_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:13:02.991145+00:00
-- url     : https://prove2.me/submissions/caf3e4f8-449f-4ad4-aca2-77d0b8fe0812

/-
Kakeya/Basic.lean

Basic definitions for the planar Kakeya problem: direction vectors, unit segments,
Kakeya (Besicovitch) sets and the thin tubes used in the quantitative theory.
-/
import Mathlib
import Definitions.hex_7c.hex_bf.Def_Kakeya_Basic_Defs
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Theorems.hex_bd.hex_0e.Thm_Kakeya_cover_sum_bound
import Theorems.hex_88.hex_6c.Thm_Kakeya_hausdorffMeasure_ne_zero_of_cover_bound

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma dir_ofLp (θ : ℝ) (i : Fin 2) : (dir θ).ofLp i = ![Real.cos θ, Real.sin θ] i := by
  simp [dir]

end Kakeya
/-
Kakeya/Hausdorff.lean

Layer C: from a quantitative covering bound for a Kakeya set to its Hausdorff dimension.

The quantitative core of the Córdoba route (in `Kakeya.Cover`) furnishes, for every `d < 2`, a
positive constant `c` such that *every* small-diameter countable cover of `E` satisfies
`∑ₙ (diam Uₙ) ^ d ≥ c`.  This file converts such a statement into `dimH E ≥ 2`, and relates the
`Fin 2 → ℝ` model used by the tube computation to the `Plane = EuclideanSpace ℝ (Fin 2)` model
of `Kakeya.Basic`.
-/


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology Metric

namespace Kakeya

/-! ### A covering bound implies a positive lower bound for the Hausdorff measure -/



/-- **A positive Hausdorff measure at every exponent below `2` gives dimension at least `2`.** -/
theorem le_two_dimH_of_hausdorffMeasure_ne_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X}
    (h : ∀ d : NNReal, (d : ℝ) < 2 → (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) E ≠ 0) :
    (2 : ℝ≥0∞) ≤ dimH E := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcon
  have hdR : (d : ℝ) < 2 := by exact_mod_cast hd2
  have hdle : (d : ℝ≥0∞) ≤ dimH E := le_dimH_of_hausdorffMeasure_ne_zero (h d hdR)
  exact absurd (lt_of_lt_of_le hd1 hdle) (lt_irrefl _)

/-- The Hausdorff dimension of a subset of `Fin 2 → ℝ` is at most `2`. -/
theorem dimH_le_two_fin2 (E : Set (Fin 2 → ℝ)) : dimH E ≤ (2 : ℝ≥0∞) := by
  have h : dimH (univ : Set (Fin 2 → ℝ)) = (2 : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior (s := (univ : Set (Fin 2 → ℝ)))
      (by rw [interior_univ]; exact univ_nonempty)]
    simp
  exact (dimH_mono (subset_univ E)).trans h.le

/-! ### The two models of the plane

`Kakeya.Basic` works on `Plane = EuclideanSpace ℝ (Fin 2) = WithLp 2 (Fin 2 → ℝ)`, while the tube
computation of `Kakeya.Tube` works on the underlying `Fin 2 → ℝ` with the sup norm.  The map
`WithLp.ofLp` is one-Lipschitz with a `√2`-antilipschitz inverse, so it preserves Hausdorff
dimension and does not increase the Hausdorff measure. -/

lemma lipschitzWith_ofLp : LipschitzWith 1 (WithLp.ofLp : Plane → (Fin 2 → ℝ)) :=
  PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)

/-- The underlying-function map preserves Hausdorff dimension. -/
lemma dimH_ofLp_image (s : Set Plane) : dimH (WithLp.ofLp '' s) = dimH s :=
  le_antisymm (LipschitzWith.dimH_image_le lipschitzWith_ofLp s)
    (AntilipschitzWith.le_dimH_image (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)) s)

lemma ofLp_dir (θ : ℝ) : (dir θ).ofLp = dirFi2 θ := by
  ext i; exact dir_ofLp θ i

/-- A Kakeya set in `Plane` gives a Kakeya set in the `Fin 2 → ℝ` model. -/
lemma isKakeyaSet_ofLp_image {E : Set Plane} (hE : IsKakeyaSet E) :
    ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ (WithLp.ofLp '' E) := by
  intro θ
  obtain ⟨A, hA⟩ := hE θ
  refine ⟨A.ofLp, ?_⟩
  rintro x ⟨t, ht, rfl⟩
  refine ⟨A + t • dir θ, hA ⟨t, ht, rfl⟩, ?_⟩
  ext i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofLp_dir]

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric

open Kakeya



theorem solution (E : Set Plane) (hE : IsKakeyaSet E) :
    dimH E = 2 := by
  -- Move to the `Fin 2 → ℝ` model, where the tube computation lives.
  have hF : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ (WithLp.ofLp '' E) :=
    isKakeyaSet_ofLp_image hE
  -- Positive Hausdorff measure at every exponent below `2`.
  have hne : ∀ d : NNReal, (d : ℝ) < 2 →
      (MeasureTheory.Measure.hausdorffMeasure (d : ℝ)) (WithLp.ofLp '' E) ≠ 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · -- `H^0` is the counting measure and `E` is nonempty.
      subst hd0
      refine ne_of_gt (lt_of_lt_of_le zero_lt_one ?_)
      refine MeasureTheory.Measure.one_le_hausdorffMeasure_zero_of_nonempty ?_
      obtain ⟨a, ha⟩ := hE 0
      exact ⟨WithLp.ofLp a, ⟨a, ha ⟨0, by norm_num, by simp⟩, rfl⟩⟩
    · -- `0 < d < 2`: the covering bound of `Kakeya.Cover`.
      have hdpos : (0 : NNReal) < d := lt_of_le_of_ne bot_le (Ne.symm hd0)
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
      have hd2 : (d : ℝ) < 2 := by exact_mod_cast hd
      obtain ⟨c, hc, hbound⟩ := cover_sum_bound hF (d : ℝ) hdR hd2
      exact hausdorffMeasure_ne_zero_of_cover_bound (X := Fin 2 → ℝ) hdR
        (r := ENNReal.ofReal (1 / 16)) (by positivity) hc
        (fun t ht hcov => hbound t ht hcov)
  have h2 : (2 : ℝ≥0∞) ≤ dimH (WithLp.ofLp '' E) :=
    le_two_dimH_of_hausdorffMeasure_ne_zero hne
  rw [← dimH_ofLp_image E]
  exact le_antisymm (dimH_le_two_fin2 (WithLp.ofLp '' E)) h2
