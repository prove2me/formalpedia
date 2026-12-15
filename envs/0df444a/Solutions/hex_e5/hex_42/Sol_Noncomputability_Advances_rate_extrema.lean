-- Prove2me | solution 1 for Noncomputability.Advances.rate_extrema
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:55.450661+00:00
-- url     : https://prove2.me/submissions/973cf686-a2f8-4db2-b99a-9f04f8c80639

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_42.hex_de.Def_NCCode01
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Manuscript.RateExtrema -/
section
/-! # Attainment of the finite-block extrema

The input to a block is a single state on the full tensor product.
Unit vectors on that space suffice for minimum output entropy. For the
coherent information maximum, a second copy purifies an arbitrary input.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open CapacityPositivity
open scoped Matrix ComplexOrder

private abbrev Vectors (I : Type) [Fintype I] :=
  {v : I → ℂ // ∑ i, Complex.normSq (v i) = 1}

private theorem compact_vectors (I : Type) [Fintype I] : CompactSpace (Vectors I) := by
  apply (isCompact_iff_compactSpace (s := {v : I → ℂ | ∑ i, Complex.normSq (v i) = 1})).mp
  apply (isCompact_closedBall (0 : I → ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (continuous_apply i)) continuous_const
  · intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : Complex.normSq (v i) ≤ 1 :=
      (Finset.single_le_sum (f := fun j => Complex.normSq (v j))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans_eq hv
    rwa [Complex.normSq_eq_norm_sq, sq_le_one_iff_abs_le_one, abs_norm] at h

section
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

private def coefficients (v : Vectors (I × I)) : Matrix I I ℂ :=
  Matrix.of fun i j => v.val (i,j)

private def reduced (v : Vectors (I × I)) : DensityMatrix I :=
  bipartiteLeft (coefficients v) (by
    apply Complex.ext
    · rw [Net.trace_gram, Complex.one_re]
      simpa only [coefficients, Matrix.of_apply, Fintype.sum_prod_type,
        Complex.normSq_eq_norm_sq] using v.property
    · exact (Complex.nonneg_iff.mp
        (Matrix.posSemidef_self_mul_conjTranspose (coefficients v)).trace_nonneg).2.symm)

private theorem reduced_surjective : Function.Surjective (reduced (I := I)) := by
  intro ρ
  obtain ⟨A, ha, ht⟩ := Net.factor ρ
  have hv : ∑ p : I × I, Complex.normSq (A p.1 p.2) = 1 := by
    rw [Net.trace_gram] at ht
    simpa only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq] using ht
  exact ⟨⟨fun p => A p.1 p.2, hv⟩, DensityMatrix.ext ha⟩

private theorem coherent_max [Nonempty I] (N : KrausChannel I O K) :
    ∃ ρ, Channel.coherent N ρ = Channel.quantumInfo N := by
  let _ := compact_vectors (I × I)
  have ha : Continuous (coefficients (I := I)) :=
    continuous_matrix fun i j => (continuous_apply (i,j)).comp continuous_subtype_val
  have hr : Continuous (fun x : Vectors (I × I) => (reduced x).matrix) :=
    ha.matrix_mul ha.matrix_conjTranspose
  have hc : Continuous (Channel.coherent N ∘ reduced) :=
    continuous_iff_continuousAt.mpr fun x => coherent_tendsto N (hr.tendsto x)
  have h := isCompact_range hc
  rw [reduced_surjective.range_comp] at h
  obtain ⟨z, hz⟩ := h.exists_isGreatest ⟨_, maximallyMixed I, rfl⟩
  obtain ⟨ρ, hρ⟩ := hz.1
  exact ⟨ρ, hρ.trans hz.csSup_eq.symm⟩

omit [DecidableEq K] in
private theorem pure_continuous (N : KrausChannel I O K) :
    Continuous (fun v : Vectors I => (N.output (pureState v.val v.property)).vonNeumann) := by
  let state (v : Vectors I) := pureState v.val v.property
  have hval : Continuous (fun v : Vectors I => v.val) := continuous_subtype_val
  have hv : Continuous (fun v : Vectors I => (state v).matrix) :=
    hval.matrix_vecMulVec hval.star
  exact continuous_iff_continuousAt.mpr fun v =>
    entropy_tendsto (σ := fun w => N.output (state w)) (ρ := N.output (state v))
      (output_tendsto N (σ := state) (ρ := state v) (hv.tendsto v))

omit [DecidableEq K] in
private theorem entropy_min [Nonempty I] (N : KrausChannel I O K) :
    ∃ (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
      (N.output (pureState v hv)).vonNeumann = N.minimumEntropy := by
  let _ := compact_vectors I
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let u : Vectors I := ⟨fun j => if j = i then 1 else 0, by simp⟩
  obtain ⟨m, hm⟩ := (isCompact_range (pure_continuous N)).exists_isLeast ⟨_, u, rfl⟩
  obtain ⟨x, hx⟩ := hm.1
  have le : m ≤ N.minimumEntropy := by
    apply (Channel.le_minimumEntropy_iff_pure N m).mpr
    intro v hv
    exact hm.2 ⟨⟨v,hv⟩, rfl⟩
  exact ⟨x.val, x.property, le_antisymm (hx.trans_le le)
    ((Channel.le_minimumEntropy_iff_pure N N.minimumEntropy).mp le_rfl x.val x.property)⟩
end

/-- At every positive length, coherent information attains its maximum
and output entropy attains its minimum on a pure input. -/
theorem rate_extrema (T : Channel) (n : ℕ) :
    let N := positiveTensorPower T.kraus n
    (∃ ρ, Channel.coherent N ρ / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.q n) ∧
    (∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
      (N.output (pureState v hv)).vonNeumann / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.h n) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  obtain ⟨ρ, hρ⟩ := coherent_max (positiveTensorPower T.kraus n)
  obtain ⟨v, hv, he⟩ := entropy_min (positiveTensorPower T.kraus n)
  exact ⟨⟨ρ, by rw [hρ]; rfl⟩, ⟨v, hv, by rw [he]; rfl⟩⟩

end Noncomputability.Advances
end
end

open Noncomputability
open Nonadditivity Entropy Channels RegularizedHolevo

theorem solution : ∀ (T : Channel) (n : ℕ),
    let N := positiveTensorPower T.kraus n
    (∃ ρ, Channel.coherent N ρ / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.q n) ∧
    (∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ)
      (hv : ∑ i, Complex.normSq (v i) = 1),
      (N.output (pureState v hv)).vonNeumann / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.h n) :=
  @Noncomputability.Advances.rate_extrema
