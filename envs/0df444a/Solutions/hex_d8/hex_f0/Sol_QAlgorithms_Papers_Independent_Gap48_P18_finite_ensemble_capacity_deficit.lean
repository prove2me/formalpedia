-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.finite_ensemble_capacity_deficit
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:50:12.549018+00:00
-- url     : https://prove2.me/submissions/671c67c5-3ff1-4b64-b57a-cfeb5325062e

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_dd.hex_72.Thm_BosonicLearn_density_tendsto_of_entrywise
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le

/-!
The density-operator and finite-compression estimates are adapted from the
workspace proofs of Shirokov's Proposition 6 and Corollary 9. The final
trace-distance estimate uses the spectral Cauchy–Schwarz argument of the
finite quantum Pinsker proof, applied to subnormalized compressions.
-/

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped Matrix ComplexOrder ENNReal NNReal Topology ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Gap48.P18
open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble HasAverage finiteRelativeEntropy extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Support50.P17 (relativeEntropy_sum_le)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
set_option maxRecDepth 600

attribute [local instance] Classical.propDecidable Classical.decEq

namespace CapacityDeficit

/-! ### Trace size and the state topology -/

private abbrev compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) : Matrix s s ℂ :=
  X.submatrix Subtype.val Subtype.val

private theorem compression_pos {I : Type} {X : Matrix I I ℂ}
    (hX : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re)
    (s : Finset I) : (compress s X).PosSemidef := by
  classical
  have hquad (z : s → ℂ) : 0 ≤ star z ⬝ᵥ (compress s X *ᵥ z) := by
    let w : I → ℂ := fun i => if hi : i ∈ s then z ⟨i, hi⟩ else 0
    have hh := hX s w
    have heq : (star z ⬝ᵥ (compress s X *ᵥ z)) =
        ∑ i ∈ s, ∑ j ∈ s, star (w i) * X i j * w j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply, compress,
        Matrix.submatrix_apply]
      calc
        _ = ∑ i : s, ∑ j : s, star (w i.val) * (X i.val j.val * w j.val) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [w, dif_pos i.property, dif_pos j.property]
        _ = _ := by
          have h₁ (i : I) :
              (∑ j : s, star (w i) * (X i j.val * w j.val)) =
              ∑ j ∈ s, star (w i) * (X i j * w j) :=
            Finset.sum_attach s (fun j => star (w i) * (X i j * w j))
          simp_rw [h₁]
          exact Finset.sum_attach s (fun i => ∑ j ∈ s, star (w i) * (X i j * w j))
    rw [heq]
    exact Complex.nonneg_iff.mpr ⟨hh.2, hh.1.symm⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ hquad
  rw [isSymmetric_toEuclideanLin_iff.symm, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hh := (Complex.nonneg_iff.mp (hquad (WithLp.ofLp v))).2
  have hreal : conj (star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v)) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    exact Complex.conj_eq_iff_im.mpr hh.symm
  have hv : inner ℂ v ((compress s X).toEuclideanLin v) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    change inner ℂ (WithLp.toLp 2 (WithLp.ofLp v))
      (WithLp.toLp 2 (compress s X *ᵥ WithLp.ofLp v)) = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [← inner_conj_symm ((compress s X).toEuclideanLin v) v, hv, hreal]
  exact hreal


private theorem psd_of_quadratic {I : Type} {X : Matrix I I ℂ}
    (hX : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re) : X.PosSemidef := by
  classical
  refine ⟨?_, fun z => ?_⟩
  · ext i j
    let s : Finset I := {i, j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (compression_pos hX s).isHermitian.apply ⟨i, hi⟩ ⟨j, hj⟩
  · have h := hX z.support z
    exact Complex.nonneg_iff.mpr ⟨h.2, h.1.symm⟩

private theorem density_psd {I : Type} {X : Matrix I I ℂ} (hX : IsDensity X) :
    X.PosSemidef := psd_of_quadratic hX.2.1

private abbrev gramCore {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    PreInnerProductSpace.Core ℂ (I →₀ ℂ) where
  inner f g := f.sum fun i xi => g.sum fun j xj => star xi * X i j * xj
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    apply Finsupp.sum_congr
    intro i hi
    apply Finsupp.sum_congr
    intro j hj
    rw [map_mul, map_mul, ← starRingEnd_apply, ← hX.isHermitian.apply]
    simp only [starRingEnd_apply, star_star]
    ring
  re_inner_nonneg f := (Complex.nonneg_iff.mp (hX.2 f)).1
  add_left x y z := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left x y r := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

/-- Complete the space of finitely supported vectors for the positive form of `X`. -/
private theorem gramRepresentation {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    ∃ (J : Type) (v : I → Hilbert J), ∀ i j,
      X i j = ∑' k, v i k * star (v j k) := by
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := gramCore hX)
  let := InnerProductSpace.ofCore (gramCore hX)
  let v (i : I) := ((Finsupp.single i (1 : ℂ) : I →₀ ℂ) :
    UniformSpace.Completion (I →₀ ℂ))
  obtain ⟨J, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := UniformSpace.Completion (I →₀ ℂ))
  refine ⟨J, fun i => star (b.repr (v i)), fun i j => ?_⟩
  have hv : inner ℂ (v i) (v j) = X i j := by
    rw [UniformSpace.Completion.inner_coe]
    change (Finsupp.single i (1 : ℂ)).sum (fun a xa =>
      (Finsupp.single j (1 : ℂ)).sum (fun c xc => star xa * X a c * xc)) = X i j
    simp
  rw [← hv, ← b.repr.inner_map_map (v i) (v j), lp.inner_eq_tsum]
  simp [RCLike.inner_apply, lp.star_apply, mul_comm]

private theorem hilbertNormSq {I : Type} (x : Hilbert I) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x

private theorem norm_pair_le {I : Type} (x y : Hilbert I) (i j : I) :
    ‖x i * star (y j)‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x i)
    (lp.norm_apply_le_norm (by norm_num) y j) (norm_nonneg _) (norm_nonneg _)

/-- Discard zero-cost summands and enumerate the remaining support. -/
private theorem traceSize_le_series {I J : Type} {X : Matrix I I ℂ}
    (x y : J → Hilbert I) (hs : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hX : ∀ i j, X i j = ∑' k, x k i * star (y k j)) :
    (Nonempty (NuclearExpansion X)) ∧
      traceSize X ≤ ENNReal.ofReal (∑' k, ‖x k‖ * ‖y k‖) := by
  classical
  let c (k : J) := ‖x k‖ * ‖y k‖
  let S := Function.support c
  have : Countable S := hs.countable_support.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let a : ℕ → Hilbert I := Function.extend f (fun k : S => x k) 0
  let b : ℕ → Hilbert I := Function.extend f (fun k : S => y k) 0
  have ha (k : S) : a (f k) = x k := hf.extend_apply _ _ _
  have hb (k : S) : b (f k) = y k := hf.extend_apply _ _ _
  have hz (n : ℕ) (hn : n ∉ Set.range f) : a n = 0 :=
    Function.extend_apply' _ _ _ hn
  have hnew : Summable (fun n => ‖a n‖ * ‖b n‖) := by
    refine (hf.summable_iff (fun n hn => by simp [hz n hn])).mp ?_
    change Summable (fun k : S => ‖a (f k)‖ * ‖b (f k)‖)
    have hh : Summable (fun k : S => ‖x k‖ * ‖y k‖) := hs.subtype S
    exact hh.congr fun k => by rw [ha, hb]
  have hsum : (∑' n, ‖a n‖ * ‖b n‖) = ∑' k, c k := by
    rw [← hf.tsum_eq (f := fun n => ‖a n‖ * ‖b n‖) (by
      intro n hn
      by_contra ht
      exact hn (by simp [hz n ht]))]
    simp only [ha, hb]
    exact tsum_subtype_eq_of_support_subset Set.Subset.rfl
  have heq (i j : I) : X i j = ∑' n, a n i * star (b n j) := by
    rw [hX, ← hf.tsum_eq (f := fun n => a n i * star (b n j)) (by
      intro n hn
      by_contra ht
      exact hn (by simp [hz n ht]))]
    simp only [ha, hb]
    symm
    refine tsum_subtype_eq_of_support_subset (s := S) (f := fun k => x k i * star (y k j)) ?_
    intro k hk
    contrapose! hk
    have hk' : c k = 0 := Function.notMem_support.mp hk
    exact Function.notMem_support.mpr (norm_le_zero_iff.mp
      ((norm_pair_le (x k) (y k) i j).trans_eq hk'))
  let e : NuclearExpansion X := ⟨a, b, hnew, heq⟩
  exact ⟨⟨e⟩, (iInf_le _ e).trans (le_of_eq (congrArg ENNReal.ofReal hsum))⟩

private theorem nuclear_coeff_norm_summable {I : Type} {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    Summable (fun k => ‖e.left k i * star (e.right k j)‖) :=
  e.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_pair_le (e.left k) (e.right k) i j)

private theorem traceSize_add {I : Type} (X Y : Matrix I I ℂ) :
    traceSize (X + Y) ≤ traceSize X + traceSize Y := by
  classical
  change traceSize (X + Y) ≤
    (⨅ e : NuclearExpansion X, ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)) +
    (⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖))
  rw [ENNReal.iInf_add]
  refine le_iInf fun ex => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ey => ?_
  let a : ℕ ⊕ ℕ → Hilbert I := Sum.elim ex.left ey.left
  let b : ℕ ⊕ ℕ → Hilbert I := Sum.elim ex.right ey.right
  have hcost : HasSum (fun k => ‖a k‖ * ‖b k‖)
      ((∑' k, ‖ex.left k‖ * ‖ex.right k‖) + (∑' k, ‖ey.left k‖ * ‖ey.right k‖)) :=
    HasSum.sum (f := fun k => ‖a k‖ * ‖b k‖) ex.summable.hasSum ey.summable.hasSum
  have hXY (i j : I) : (X + Y) i j = ∑' k, a k i * star (b k j) := by
    have h := HasSum.sum (f := fun k => a k i * star (b k j))
      (nuclear_coeff_norm_summable ex i j).of_norm.hasSum
      (nuclear_coeff_norm_summable ey i j).of_norm.hasSum
    rw [h.tsum_eq, Matrix.add_apply, ← ex.coefficients, ← ey.coefficients]
  refine (traceSize_le_series a b hcost.summable hXY).2.trans ?_
  rw [hcost.tsum_eq, ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity)
    (tsum_nonneg fun _ => by positivity)]

private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  have hs : Summable (fun k => ‖-e.left k‖ * ‖e.right k‖) := by simpa using e.summable
  have hX (i j : I) : (-X) i j = ∑' k, (-e.left k) i * star (e.right k j) := by
    rw [Matrix.neg_apply, e.coefficients i j]
    simp only [lp.coeFn_neg, Pi.neg_apply, neg_mul, tsum_neg]
  simpa using (traceSize_le_series (fun k => -e.left k) e.right hs hX).2

private theorem entry_le_traceSize {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  rw [e.coefficients i j]
  apply ENNReal.ofReal_le_ofReal
  have h := nuclear_coeff_norm_summable e i j
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun _ => norm_pair_le _ _ _ _) e.summable)

private theorem traceSize_pair {I : Type} (x y : Hilbert I) :
    traceSize (fun i j => x i * star (y j)) ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
  have h := traceSize_le_series (X := fun i j => x i * star (y j))
    (fun _ : Unit => x) (fun _ : Unit => y) (hasSum_fintype _).summable (fun i j => by simp)
  simpa using h.2

private theorem traceSize_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  apply le_antisymm _ bot_le
  change traceSize (fun (_ _ : I) => (0 : ℂ)) ≤ 0
  simpa using traceSize_pair (0 : Hilbert I) (0 : Hilbert I)

private theorem stateCoefficients_continuous {I : Type} (i j : I) :
    Continuous (fun X : State I => X.coefficients i j) := by
  rw [continuous_iff_continuousAt]
  intro X
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Set (State I) := {Y | traceSize (Y.coefficients - X.coefficients) < ENNReal.ofReal ε}
  have ho : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
  have hm : X ∈ U := by
    change traceSize (X.coefficients - X.coefficients) < _
    simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr hε
  filter_upwards [ho.mem_nhds hm] with Y hY
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((entry_le_traceSize _ i j).trans_lt hY)

private def cutMatrix {I : Type} (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ := by
  classical
  exact fun i j => if i ∈ s ∧ j ∈ s then X i j else 0

private def mass {I : Type} (s : Finset I) (X : Matrix I I ℂ) : ℝ := ∑ i ∈ s, (X i i).re

private theorem trace_compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) :
    (compress s X).trace.re = mass s X := by
  simpa [Matrix.trace, Complex.re_sum, mass] using
    (Finset.sum_attach s (fun i => (X i i).re))

private theorem mass_le_one {I : Type} (X : State I) (s : Finset I) : mass s X.coefficients ≤ 1 := by
  have h := density_psd X.density
  rw [← X.density.2.2.2]
  exact X.density.2.2.1.sum_le_tsum s fun i _ => (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
private theorem holderTwo : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
  simpa using Real.HolderConjugate.two_two

private theorem gram_diag {I J : Type} {X : Matrix I I ℂ} (v : I → Hilbert J)
    (hv : ∀ i j, X i j = ∑' k, v i k * star (v j k)) (i : I) : (X i i).re = ‖v i‖ ^ 2 := by
  rw [hv]
  have h : Summable (fun k => v i k * star (v i k)) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_star] using lp.summable_mul holderTwo (v i) (v i)
  change Complex.reCLM (∑' k, v i k * star (v i k)) = _
  rw [Complex.reCLM.map_tsum h]
  calc
    (∑' k, Complex.reCLM (v i k * star (v i k))) = ∑' k, ‖v i k‖ ^ 2 := by
      apply tsum_congr
      intro k
      change (v i k * conj (v i k)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := (hilbertNormSq (v i)).tsum_eq

private theorem gram_entry_le {I J : Type} {X : Matrix I I ℂ} (v : I → Hilbert J)
    (hv : ∀ i j, X i j = ∑' k, v i k * star (v j k)) (i j : I) :
    ‖X i j‖ ≤ ‖v i‖ * ‖v j‖ := by
  rw [hv]
  have hs := lp.summable_mul holderTwo (v i) (v j)
  simp only [← norm_star (v j _), ← norm_mul] at hs
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simpa only [norm_mul, norm_star] using lp.tsum_mul_le_mul_norm' holderTwo (v i) (v j)

private theorem state_entry_le_one {I : Type} (ρ : State I) (i j : I) :
    ‖ρ.coefficients i j‖ ≤ 1 := by
  obtain ⟨J, v, hv⟩ := gramRepresentation (density_psd ρ.density)
  have hvle (i : I) : ‖v i‖ ≤ 1 := by
    have h := mass_le_one ρ ({i} : Finset I)
    simp only [mass, Finset.sum_singleton, gram_diag v hv] at h
    nlinarith [norm_nonneg (v i)]
  exact (gram_entry_le v hv i j).trans (by simpa using mul_le_mul (hvle i) (hvle j) (norm_nonneg _) (by norm_num))

/-- Exchange the two indices of a square-summable family to form Hilbert-space columns. -/
private theorem gram_columns {I J : Type} (v : I → Hilbert J)
    (hs : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ c : J → Hilbert I, (∀ i k, c k i = v i k) ∧
      HasSum (fun k => ‖c k‖ ^ 2) (∑' i, ‖v i‖ ^ 2) := by
  let f (p : I × J) := ‖v p.1 p.2‖ ^ 2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2
    refine ⟨fun i => (hilbertNormSq (v i)).summable, ?_⟩
    simpa only [f, (hilbertNormSq (v _)).tsum_eq] using hs
  let g (p : J × I) := ‖v p.2 p.1‖ ^ 2
  have hg : Summable g := ((Equiv.prodComm J I).summable_iff (f := f)).2 hf
  let c (k : J) : Hilbert I := ⟨fun i => v i k, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hg.prod_factor k)⟩
  have hc (k : J) : (∑' i, g (k, i)) = ‖c k‖ ^ 2 := (hilbertNormSq (c k)).tsum_eq
  refine ⟨c, fun _ _ => rfl, ?_⟩
  have hs' : Summable (fun k => ‖c k‖ ^ 2) := by
    simpa only [hc] using ((summable_prod_of_nonneg (f := g) (fun _ => sq_nonneg _)).mp hg).2
  convert hs'.hasSum using 1
  calc
    (∑' i, ‖v i‖ ^ 2) = ∑' i, ∑' k, f (i, k) := by
      simp only [f, (hilbertNormSq (v _)).tsum_eq]
    _ = ∑' p, f p := (hf.tsum_prod' fun i => (hilbertNormSq (v i)).summable).symm
    _ = ∑' p, g p := ((Equiv.prodComm J I).tsum_eq f).symm
    _ = ∑' k, ‖c k‖ ^ 2 := by rw [hg.tsum_prod' hg.prod_factor]; simp only [hc]

private theorem psd_traceClass {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef)
    (hs : Summable (fun i => (X i i).re)) : Nonempty (NuclearExpansion X) := by
  obtain ⟨J, v, hv⟩ := gramRepresentation hX
  rw [show (fun i => (X i i).re) = (fun i => ‖v i‖ ^ 2) from funext (gram_diag v hv)] at hs
  obtain ⟨c, hc, hsum⟩ := gram_columns v hs
  exact (traceSize_le_series c c (by simpa [pow_two] using hsum.summable)
    (fun i j => by simpa only [hc] using hv i j)).1

/-- Splitting the Gram representation into retained and discarded coordinates
bounds the discarded part by the square root of its diagonal mass. -/
private theorem traceSize_sub_cut {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef)
    (hs : Summable (fun i => (X i i).re)) (htr : (∑' i, (X i i).re) = 1) (s : Finset I) :
    traceSize (X - cutMatrix s X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) ∧
      traceSize (cutMatrix s X - X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
  classical
  obtain ⟨J, v, hv⟩ := gramRepresentation hX
  let t (i : I) : Hilbert J := if i ∈ s then 0 else v i
  let u (i : I) : Hilbert J := if i ∈ s then v i else 0
  have hs' : HasSum (fun i => ‖v i‖ ^ 2) 1 := by simpa only [← gram_diag v hv] using htr ▸ hs.hasSum
  have ht : HasSum (fun i => ‖t i‖ ^ 2) (1 - mass s X) := by
    have hfn : (fun i => ‖t i‖ ^ 2) = {i | i ∉ s}.indicator (fun i => (X i i).re) := by
      funext i
      by_cases hi : i ∈ s <;> simp [t, hi, gram_diag v hv]
    rw [hfn]
    let f (i : I) := (X i i).re
    let S : Set I := {i | i ∉ s}
    have hsS : Summable (S.indicator f) := (summable_subtype_iff_indicator).mp (hs.subtype S)
    change HasSum (S.indicator f) _
    convert hsS.hasSum using 1
    rw [← tsum_subtype S f]
    have he := hs.sum_add_tsum_subtype_compl s
    change mass s X + (∑' i : S, f i.val) = _ at he
    rw [htr] at he
    linarith
  have hu : HasSum (fun i => ‖u i‖ ^ 2) (mass s X) := by
    have hfn : (fun i => ‖u i‖ ^ 2) = (s : Set I).indicator (fun i => (X i i).re) := by
      funext i
      by_cases hi : i ∈ s <;> simp [u, hi, gram_diag v hv]
    rw [hfn]
    let f (i : I) := (X i i).re
    have hsS : Summable ((s : Set I).indicator f) :=
      summable_subtype_iff_indicator.mp (hs.subtype (s : Set I))
    change HasSum ((s : Set I).indicator f) _
    convert hsS.hasSum using 1
    rw [← tsum_subtype (s : Set I) f]
    exact (Finset.tsum_subtype s f).symm
  obtain ⟨a, ha, hsa⟩ := gram_columns v hs'.summable
  obtain ⟨b, hb, hsb⟩ := gram_columns t ht.summable
  obtain ⟨c, hc, hsc⟩ := gram_columns u hu.summable
  rw [hs'.tsum_eq] at hsa
  rw [ht.tsum_eq] at hsb
  rw [hu.tsum_eq] at hsc
  have hmass : mass s X ≤ 1 := by
    rw [← htr]
    exact hs.sum_le_tsum s fun i _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1
  have bound (x y : J → Hilbert I) {r q : ℝ} (hx : HasSum (fun k => ‖x k‖ ^ 2) r)
      (hy : HasSum (fun k => ‖y k‖ ^ 2) q) :
      traceSize (fun i j => ∑' k, x k i * star (y k j)) ≤ ENNReal.ofReal (√r * √q) := by
    have H := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (fun k => norm_nonneg (x k)) (fun k => norm_nonneg (y k))
      (by simpa only [Real.rpow_two] using hx.summable)
      (by simpa only [Real.rpow_two] using hy.summable)
    have hH : (∑' k, ‖x k‖ * ‖y k‖) ≤ √r * √q := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_two, hx.tsum_eq, hy.tsum_eq] using H.2
    exact (traceSize_le_series _ _ H.1 (fun _ _ => rfl)).2.trans (ENNReal.ofReal_le_ofReal hH)
  let U : Matrix I I ℂ := fun i j => ∑' k, b k i * star (a k j)
  let V : Matrix I I ℂ := fun i j => ∑' k, c k i * star (b k j)
  have heq : X - cutMatrix s X = U + V := by
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply]
    dsimp only [U, V]
    simp only [ha, hb, hc, cutMatrix]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [t, u, hi, hj, hv]
  have hab := bound b a hsb hsa
  have hcb := bound c b hsc hsb
  have hR : √(1 - mass s X) * √1 + √(mass s X) * √(1 - mass s X) ≤ 2 * √(1 - mass s X) := by
    have h := Real.sqrt_le_sqrt hmass
    rw [Real.sqrt_one] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg (1 - mass s X))]
  have hadd : ENNReal.ofReal (√(1 - mass s X) * √1) +
      ENNReal.ofReal (√(mass s X) * √(1 - mass s X)) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hR
  have hmain : traceSize (X - cutMatrix s X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
    rw [heq]
    exact (traceSize_add _ _).trans ((add_le_add hab hcb).trans hadd)
  exact ⟨hmain, (by rw [← neg_sub]; exact (traceSize_neg_le _).trans hmain)⟩
private theorem state_induced {I : Type} [Countable I] :
    (inferInstance : TopologicalSpace (State I)) = TopologicalSpace.induced State.coefficients inferInstance := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp (continuous_pi fun i => continuous_pi fun j => stateCoefficients_continuous i j)
  · let original : TopologicalSpace (State I) := inferInstance
    let coefficientTopology := TopologicalSpace.induced (State.coefficients : State I → Matrix I I ℂ) inferInstance
    change coefficientTopology ≤ original
    apply le_generateFrom
    rintro _ ⟨rho, r, hr, rfl⟩
    let : TopologicalSpace (State I) := coefficientTopology
    let : FirstCountableTopology (State I) :=
      TopologicalSpace.firstCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
    rw [← isClosed_compl_iff]
    apply IsSeqClosed.isClosed
    intro seq sigma hmem hseq
    by_contra! hsig
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hsig
    have hcoeff := (continuous_induced_dom : Continuous (State.coefficients : State I → Matrix I I ℂ)).continuousAt.tendsto.comp hseq
    have htrace := BosonicLearn.density_tendsto_of_entrywise (fun n => (seq n).coefficients)
      sigma.coefficients (fun n => (seq n).density) sigma.density
      (fun i j => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcoeff i)) j)
    have hsum := htrace.add (tendsto_const_nhds (x := traceSize (sigma.coefficients - rho.coefficients)))
    simp only [zero_add] at hsum
    obtain ⟨n, hn⟩ := (hsum.eventually_lt_const hsig).exists
    apply hmem n
    change traceSize ((seq n).coefficients - rho.coefficients) < ENNReal.ofReal r
    rw [← sub_add_sub_cancel (seq n).coefficients sigma.coefficients rho.coefficients]
    exact (traceSize_add _ _).trans_lt hn

private theorem state_secondCountable {I : Type} [Countable I] : SecondCountableTopology (State I) := by
  have h : @SecondCountableTopology (State I)
      (TopologicalSpace.induced (Y := I → I → ℂ) State.coefficients inferInstance) :=
    TopologicalSpace.secondCountableTopology_induced (State I) (I → I → ℂ) State.coefficients
  exact Eq.mp (congrArg (@SecondCountableTopology (State I)) (state_induced (I := I)).symm) h

private theorem state_ext {I : Type} {a b : State I} (h : a.coefficients = b.coefficients) : a = b := by
  cases a; cases b; cases h; rfl

private theorem state_t1 {I : Type} [Countable I] : T1Space (State I) := by
  have hinj : Function.Injective (State.coefficients : State I → Matrix I I ℂ) := by
    intro a b h
    cases a; cases b; cases h; rfl
  exact (show Topology.IsEmbedding (State.coefficients : State I → Matrix I I ℂ) from
    ⟨⟨state_induced⟩, hinj⟩).t1Space


/-! ### Finite relative entropy and monotonicity under compression -/

namespace RadiusFiniteContinuity

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Coefficients of `A` in the eigenbasis of `B`. -/
def W (A B : Matrix F F ℂ) (hB : B.IsHermitian) : Matrix F F ℂ :=
  star (hB.eigenvectorUnitary : Matrix F F ℂ) * A * (hB.eigenvectorUnitary : Matrix F F ℂ)

lemma tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace = ∑ k, W A B hB k k * (f (hB.eigenvalues k) : ℂ) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [show A * ((hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) * star (hB.eigenvectorUnitary : Matrix F F ℂ))
      = (A * (hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues)) * star (hB.eigenvectorUnitary : Matrix F F ℂ)
      by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, W, Function.comp_apply]
  rfl

lemma re_tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ k, (W A B hB k k).re * f (hB.eigenvalues k) := by
  rw [tr_mul_cfc A B hB f, Complex.re_sum]
  simp [Complex.mul_re]

lemma W_diag_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ W A B hB k k := by
  have h := hA.conjTranspose_mul_mul_same (hB.eigenvectorUnitary : Matrix F F ℂ)
  have := h.diag_nonneg (i := k)
  simpa [W, Matrix.star_eq_conjTranspose] using this

lemma W_re_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ (W A B hB k k).re :=
  (Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)).1

lemma W_eq_re (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = ((W A B hB k k).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)
  apply Complex.ext <;> simp [h.2]

lemma W_as_dot (A B : Matrix F F ℂ) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = star (fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) ⬝ᵥ
      (A *ᵥ fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) := by
  simp only [W, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Ustar_B_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    star (hB.eigenvectorUnitary : Matrix F F ℂ) * B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  have := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

lemma U_mul_star (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2

lemma B_mul_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      (hB.eigenvectorUnitary : Matrix F F ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  rw [← Ustar_B_U B hB]
  calc B * (hB.eigenvectorUnitary : Matrix F F ℂ)
      = ((hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ)) * B *
          (hB.eigenvectorUnitary : Matrix F F ℂ) := by rw [U_mul_star, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma ker_iff (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ k, hB.eigenvalues k = 0 → W A B hB k k = 0 := by
  set U : Matrix F F ℂ := (hB.eigenvectorUnitary : Matrix F F ℂ) with hU
  constructor
  · intro h k hk
    have hv : B *ᵥ (fun j => U j k) = 0 := by
      funext j
      have := congrFun (congrFun (B_mul_U B hB) j) k
      rw [Matrix.mul_diagonal] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, hk] using this
    have hAv : A *ᵥ (fun j => U j k) = 0 := by
      have := h (show (fun j => U j k) ∈ LinearMap.ker B.mulVecLin by simpa using hv)
      simpa using this
    rw [W_as_dot, ← hU, hAv, dotProduct_zero]
  · intro h x hx
    have hx' : B *ᵥ x = 0 := by simpa using hx
    set w := star U *ᵥ x with hw
    have hxw : x = U *ᵥ w := by
      rw [hw, Matrix.mulVec_mulVec, hU, U_mul_star, Matrix.one_mulVec]
    have hbw : ∀ k, hB.eigenvalues k ≠ 0 → w k = 0 := by
      intro k hk
      have h0 : (star U * B * U) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hxw, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
      rw [hU, Ustar_B_U] at h0
      have := congrFun h0 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Function.comp_apply, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact absurd (by simpa using h1) hk
      · exact h1
    have hAk : ∀ k, hB.eigenvalues k = 0 → A *ᵥ (fun j => U j k) = 0 := by
      intro k hk
      rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hA]
      rw [← W_as_dot]
      exact h k hk
    show A *ᵥ x = 0
    rw [hxw, Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : hB.eigenvalues k = 0
    · have := congrFun (hAk k hk) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [Matrix.mul_apply, this, zero_mul]
    · rw [hbw k hk, mul_zero]

/-- The `ε`-regularised Lindblad expression. -/
def gε (A B : Matrix F F ℂ) (ε : ℝ) : ℝ :=
  (A * cfc Real.log A).trace.re - (A * cfc (fun x => Real.log (x + ε)) B).trace.re +
    B.trace.re - A.trace.re

lemma fre_val (A B : Matrix F F ℂ) :
    (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
      (A * cfc Real.log A).trace.re - (A * cfc Real.log B).trace.re + B.trace.re - A.trace.re := by
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

/-- Lindblad's finite relative entropy is the increasing limit of its `ε`-regularisations. -/
theorem fre_iSup (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A B = ⨆ n : ℕ, ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) := by
  have hH := hB.isHermitian
  have hg : ∀ ε, gε A B ε = ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
      ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + ε) := by
    intro ε; rw [gε, re_tr_mul_cfc A B hH]; ring
  have hc0 : ∀ k, 0 ≤ (W A B hH k k).re := fun k => W_re_nonneg A B hA hH k
  have hb0 : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hB.eigenvalues_nonneg k
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1)))) := by
    refine monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hg, hg]
    have : ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / (((n+1:ℕ):ℝ) + 1)) ≤
        ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / ((n:ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
      have h1 : 1 / (((n+1:ℕ):ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
      exact Real.log_le_log (by have := hεpos (n+1); linarith [hb0 k]) (by linarith)
    linarith
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold finiteRelativeEntropy
  split_ifs with hker
  · have hz := (ker_iff A B hA hH).mp hker
    have hcz : ∀ k, hH.eigenvalues k = 0 → (W A B hH k k).re = 0 := fun k hk => by simp [hz k hk]
    have hval : (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
        ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k) := by
      rw [fre_val, re_tr_mul_cfc A B hH]; ring
    have hlim : Tendsto (fun n : ℕ => gε A B (1 / ((n:ℝ) + 1))) atTop
        (𝓝 (((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k))) := by
      simp_rw [hg]
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ => ?_)
      by_cases hk : hH.eigenvalues k = 0
      · simp [hcz k hk]
      · refine Tendsto.const_mul _ ?_
        have hpos : 0 < hH.eigenvalues k := lt_of_le_of_ne (hb0 k) (Ne.symm hk)
        have h2 : Tendsto (fun n : ℕ => hH.eigenvalues k + 1 / ((n:ℝ) + 1)) atTop
            (𝓝 (hH.eigenvalues k)) := by
          simpa using (tendsto_const_nhds (x := hH.eigenvalues k)).add hε0
        exact ((Real.continuousAt_log hpos.ne').tendsto).comp h2
    rw [hval]
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal hlim)).symm
  · have hz : ¬ ∀ k, hH.eigenvalues k = 0 → W A B hH k k = 0 :=
      fun h => hker ((ker_iff A B hA hH).mpr h)
    push Not at hz
    obtain ⟨k0, hk0, hW⟩ := hz
    have hc0pos : 0 < (W A B hH k0 k0).re := by
      rcases (hc0 k0).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [W_eq_re A B hA hH k0, ← h]; simp) hW
    symm
    rw [iSup_eq_top]
    intro r hr
    have hlow : ∀ n : ℕ, ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1) ≤ gε A B (1 / ((n:ℝ) + 1)) := by
      intro n
      rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, zero_add, one_div, Real.log_inv]
      have : ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + ((n:ℝ) + 1)⁻¹)
          ≤ ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
        have h1 : ((n:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        have h2 : 0 < ((n:ℝ) + 1)⁻¹ := by positivity
        exact Real.log_le_log (by linarith [hb0 k]) (by linarith)
      linarith
    have htend : Tendsto (fun n : ℕ => ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hc0pos ?_)
      exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop r.toReal).exists
    refine ⟨n, ?_⟩
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr.ne).symm
      _ < ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith [hlow n])

/-! ## Continuity of the regularised expression and lower semicontinuity -/

lemma spec_nonneg (M : Matrix F F ℂ) (hM : M.PosSemidef) : spectrum ℝ M ⊆ Set.Ici 0 := by
  intro x hx
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hM.eigenvalues_nonneg k

open scoped Matrix.Norms.L2Operator in
lemma cfc_contOn_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) :
    ContinuousOn (fun M : Matrix F F ℂ => cfc f M) {M | M.PosSemidef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (𝕜 := ℝ) (s := s) f (a := fun M => M) ?_ continuousOn_id
    (fun M hM => hM.isHermitian.isSelfAdjoint) hf
  refine hs.mem_nhdsSet.mpr (Set.iUnion₂_subset fun M hM => (spec_nonneg M hM).trans hsub)

lemma tendsto_cfc_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) {a : ℕ → Matrix F F ℂ} {A : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hA : A.PosSemidef) (h : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => cfc f (a n)) atTop (𝓝 (cfc f A)) := by
  have hc := (cfc_contOn_psd (F := F) f s hs hsub hf) A hA
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall ha⟩)

lemma mul_cfc_log (A : Matrix F F ℂ) (hA : A.IsHermitian) :
    A * cfc Real.log A = cfc (fun x => x * Real.log x) A := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  rw [cfc_mul (fun x => x) Real.log A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]

lemma tr_re_tendsto {M : ℕ → Matrix F F ℂ} {M0 : Matrix F F ℂ} (h : Tendsto M atTop (𝓝 M0)) :
    Tendsto (fun n => (M n).trace.re) atTop (𝓝 M0.trace.re) :=
  ((Complex.continuous_re.comp (continuous_id.matrix_trace)).tendsto M0).comp h

lemma gε_tendsto (ε : ℝ) (hε : 0 < ε) {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => gε (a n) (b n) ε) atTop (𝓝 (gε A B ε)) := by
  have h1 : Tendsto (fun n => cfc (fun x => x * Real.log x) (a n)) atTop
      (𝓝 (cfc (fun x => x * Real.log x) A)) :=
    tendsto_cfc_psd _ Set.univ isOpen_univ (Set.subset_univ _)
      (Real.continuous_mul_log.continuousOn) ha hA hta
  have h2 : Tendsto (fun n => cfc (fun x => Real.log (x + ε)) (b n)) atTop
      (𝓝 (cfc (fun x => Real.log (x + ε)) B)) := by
    refine tendsto_cfc_psd _ (Set.Ioi (-ε)) isOpen_Ioi
      (fun x hx => by simp only [Set.mem_Ici] at hx; simp only [Set.mem_Ioi]; linarith) ?_ hb hB htb
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    simp only [Set.mem_Ioi] at hx; linarith
  have h3 := tr_re_tendsto (hta.mul h2)
  have h4 := tr_re_tendsto h1
  have h5 := tr_re_tendsto hta
  have h6 := tr_re_tendsto htb
  have e : ∀ n, gε (a n) (b n) ε = (cfc (fun x => x * Real.log x) (a n)).trace.re -
      (a n * cfc (fun x => Real.log (x + ε)) (b n)).trace.re + (b n).trace.re - (a n).trace.re :=
    fun n => by rw [gε, mul_cfc_log _ (ha n).isHermitian]
  rw [show gε A B ε = (cfc (fun x => x * Real.log x) A).trace.re -
      (A * cfc (fun x => Real.log (x + ε)) B).trace.re + B.trace.re - A.trace.re by
    rw [gε, mul_cfc_log _ hA.isHermitian]]
  simp_rw [e]
  exact ((h4.sub h3).add h6).sub h5

/-- Lower semicontinuity of Lindblad's finite relative entropy on positive matrices. -/
theorem fre_lsc {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    finiteRelativeEntropy A B ≤ liminf (fun n => finiteRelativeEntropy (a n) (b n)) atTop := by
  rw [fre_iSup A B hA hB]
  refine iSup_le fun m => ?_
  have hε : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  have ht := ENNReal.tendsto_ofReal (gε_tendsto _ hε ha hb hA hB hta htb)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [fre_iSup _ _ (ha n) (hb n)]
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (gε (a n) (b n) (1 / ((m:ℝ) + 1)))) m

end RadiusFiniteContinuity
section FiniteEntropy

-- The spectral trace identities follow the finite-matrix calculation in the
-- workspace proof of `Intakethird100.P81.quantum_pinsker`.

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

end FiniteEntropy

section FiniteCalculus

attribute [local instance] Classical.decEq

private theorem interpolate_finite (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : Polynomial ℝ, Set.EqOn q.eval f S := by
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ e => e) (hS.mem_toFinset.mpr hx)

private theorem cfc_xlogx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  calc
    _ = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
      cfc_mul id Real.log A continuousOn_id (A.finite_real_spectrum.continuousOn Real.log)
    _ = _ := congrArg (fun B => B * cfc Real.log A) (cfc_id ℝ A hA.isSelfAdjoint)

private def blockHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (Matrix ι ι ℂ × Matrix κ κ ℂ) →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := by ext i j; cases i <;> cases j <;> rfl
  map_one' := fromBlocks_one
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [smul_zero, fromBlocks_one] using
      (fromBlocks_smul r (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) 1).symm

private theorem cfc_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let φ := blockHom (ι := ι) (κ := κ)
  let C := fromBlocks A 0 0 B
  have hC : C.IsHermitian := by
    simp [C, IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  obtain ⟨q, hq⟩ := interpolate_finite f
    ((A.finite_real_spectrum.union B.finite_real_spectrum).union C.finite_real_spectrum)
  have ha : cfc f A = q.aeval A :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inl hx))).symm).trans (cfc_polynomial q A hA)
  have hb : cfc f B = q.aeval B :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inr hx))).symm).trans (cfc_polynomial q B hB)
  have hc : cfc f C = q.aeval C :=
    (cfc_congr fun x hx => (hq (Or.inr hx)).symm).trans (cfc_polynomial q C hC)
  change cfc f C = φ (cfc f A, cfc f B)
  rw [ha, hb, hc]
  change q.aeval (φ (A, B)) = φ (q.aeval A, q.aeval B)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]

open scoped MatrixOrder
private def relativeRaw {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : ℝ :=
  (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re
open RadiusFiniteContinuity (W W_re_nonneg W_eq_re W_as_dot ker_iff fre_val)

private lemma klein_sc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ a * Real.log a - a * Real.log b + b - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp; linarith
  · have hb' : 0 < b := lt_of_le_of_ne hb (fun h0 => absurd (hab h0.symm) h.ne')
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hb')
    rw [Real.log_div h.ne' hb'.ne', inv_div] at h1
    have h2 : a * (1 - b / a) ≤ a * (Real.log a - Real.log b) := mul_le_mul_of_nonneg_left h1 ha
    have e : a * (1 - b / a) = a - b := by field_simp
    nlinarith
private theorem radius_col_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (j : F) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem radius_row_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (i : F) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private def trD {F : Type} [Fintype F] [DecidableEq F] (X Y : Matrix F F ℂ) : ℝ :=
  (X * cfc Real.log X - X * cfc Real.log Y + Y - X).trace.re

private theorem trD_trace_lower {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (k : ℝ) (hk : 0 < k) : Real.log k * X.trace.re + (1 - k) * Y.trace.re ≤ trD X Y := by
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  have hXeq : X = U * diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) * star U :=
    hX.isHermitian.spectral_theorem
  let w (i j : F) : ℝ := Complex.normSq
    ((star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)) i j)
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  have hz : ∀ j, y j = 0 → W X Y hY.isHermitian j j = 0 :=
    (ker_iff X Y hX hY.isHermitian).mp hK
  let C := star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem
    (Unitary.star_mem hX.isHermitian.eigenvectorUnitary.2) hY.isHermitian.eigenvectorUnitary.2
  have hsumY (j : F) : ∑ i, w i j = 1 := radius_col_normSq hC j
  have hsumX (i : F) : ∑ j, w i j = 1 := radius_row_normSq hC i
  have hdiag j : (W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
    have he : W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
      unfold W
      change star V * X * V = _
      calc
        star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by
          rw [← hXeq]
        _ = _ := by simp only [C, V, star_mul, star_star, mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsupp i j (hj : y j = 0) (hw : w i j ≠ 0) : x i = 0 := by
    have he := hdiag j
    rw [hz j hj, Complex.zero_re] at he
    have hnon (k : F) : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have h := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hnon k) (Finset.mem_univ i)
    rw [← he] at h
    exact (mul_eq_zero.mp (h.antisymm (hnon i))).resolve_right hw
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [RadiusFiniteContinuity.re_tr_mul_cfc X X hX.isHermitian, W, RadiusFiniteContinuity.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  have htraceX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have htraceY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hterm (i j : F) : (Real.log k * x i + (1 - k) * y j) * w i j ≤
      (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j := by
    by_cases hw : w i j = 0
    · simp [hw]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    by_cases hj : y j = 0
    · simp [hj, hsupp i j hj hw]
    have h := klein_sc (x i) (k * y j) (hX.eigenvalues_nonneg i)
      (mul_nonneg hk.le (hY.eigenvalues_nonneg j)) (fun hh => False.elim ((mul_ne_zero hk.ne' hj) hh))
    rw [Real.log_mul hk.ne' hj] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm i j
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumX, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hsumY, mul_one]
  rw [trD, fre_val, hlogX, RadiusFiniteContinuity.re_tr_mul_cfc X Y hY.isHermitian, htraceX, htraceY]
  simp_rw [hdiag, Finset.sum_mul]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [row (fun i => Real.log k * x i), col (fun j => 1 * y j), col (fun j => k * y j),
    row (fun i => x i * Real.log (x i)), col y, row x] at h
  simp only [one_mul, ← Finset.mul_sum] at h
  rw [sub_mul, one_mul]
  simpa only [mul_right_comm] using h

private theorem trD_nonneg {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) : 0 ≤ trD X Y := by
  simpa using trD_trace_lower hX hY hK 1 zero_lt_one

private theorem finiteD_trace_lower {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (k : ℝ) (hk : 0 < k) :
    ENNReal.ofReal (Real.log k * X.trace.re + (1 - k) * Y.trace.re) ≤ finiteRelativeEntropy X Y := by
  unfold finiteRelativeEntropy
  split
  · exact ENNReal.ofReal_le_ofReal (trD_trace_lower hX hY ‹_› k hk)
  · exact le_top

private theorem relativeRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) : 0 ≤ relativeRaw A B := trD_nonneg hA hB hs

end FiniteCalculus
section RelativeCompression

open scoped MatrixOrder
attribute [local instance] Classical.decEq

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem supported_iff {A B : Matrix n n ℂ} :
    IsSupported A B ↔ ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0 := by
  rfl

private theorem supported_scale {A B : Matrix n n ℂ} {r : ℝ} (hr : r ≠ 0) :
    IsSupported (r • A) (r • B) ↔ IsSupported A B := by
  simp only [supported_iff, smul_mulVec, smul_eq_zero, hr, false_or]

private theorem mul_support_cfc {A B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hs : IsSupported A B) : A * cfc (fun x : ℝ => if x = 0 then 0 else 1) B = A := by
  let U : Matrix n n ℂ := hB.eigenvectorUnitary
  have hU : U ∈ unitary (Matrix n n ℂ) := hB.eigenvectorUnitary.property
  rw [spectral_cfc hB]
  change A * (U * diagonal (fun i => ((if hB.eigenvalues i = 0 then 0 else 1 : ℝ) : ℂ)) * Uᴴ) = A
  rw [← mul_assoc, ← mul_assoc]
  have heq : (A * U) * diagonal (fun i => ((if hB.eigenvalues i = 0 then 0 else 1 : ℝ) : ℂ)) = A * U := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : hB.eigenvalues j = 0
    · have hv : B *ᵥ (fun k => U k j) = 0 := by
        change B *ᵥ ⇑(hB.eigenvectorBasis j) = 0
        rw [hB.mulVec_eigenvectorBasis, hj, zero_smul]
      have hz := congrFun (supported_iff.mp hs _ hv) i
      change (∑ k, A i k * U k j) = 0 at hz
      simp [hj, Matrix.mul_apply, hz]
    · simp [hj]
  have hu : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  rw [heq, mul_assoc, hu, mul_one]

private theorem supported_log_scale {A B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hs : IsSupported A B) {r : ℝ} (hr : r ≠ 0) :
    A * cfc Real.log (r • B) = A * cfc Real.log B + Real.log r • A := by
  let e : ℝ → ℝ := fun x => if x = 0 then 0 else 1
  have hf (x : ℝ) : Real.log (r * x) = Real.log x + Real.log r * e x := by
    by_cases hx : x = 0
    · simp [e, hx]
    · rw [Real.log_mul hr hx]
      simp [e, hx, add_comm]
  rw [← cfc_comp_const_mul r Real.log B
      ((B.finite_real_spectrum.image _).continuousOn _) hB.isSelfAdjoint]
  simp_rw [hf]
  rw [cfc_add (a := B) Real.log (fun x => Real.log r * e x)
    (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_const_mul (Real.log r) e B (B.finite_real_spectrum.continuousOn _),
    Matrix.mul_add, Matrix.mul_smul, mul_support_cfc hB hs]

private def coreRelative (A B : Matrix n n ℂ) : ℝ :=
  (A * cfc Real.log A - A * cfc Real.log B).trace.re

private theorem coreRelative_scale {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hs : IsSupported A B) {r : ℝ} (hr : r ≠ 0) :
    coreRelative (r • A) (r • B) = r * coreRelative A B := by
  unfold coreRelative
  rw [Matrix.smul_mul, Matrix.smul_mul, supported_log_scale hA (show IsSupported A A from le_refl _) hr,
    supported_log_scale hB hs hr, ← smul_sub, add_sub_add_right_eq_sub,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
  simp

private theorem relativeEntropy_eq_core {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hs : IsSupported A B) : relativeEntropy A B = (coreRelative A B : EReal) := by
  simp [relativeEntropy, hs, cfc_xlogx A hA, coreRelative]

private theorem supported_conj_iff {A B U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    IsSupported (U * A * Uᴴ) (U * B * Uᴴ) ↔ IsSupported A B := by
  have hs : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hinj (x : n → ℂ) (hx : U *ᵥ x = 0) : x = 0 := by
    have h := congrArg (fun y => Uᴴ *ᵥ y) hx
    simpa only [mulVec_mulVec, mulVec_zero, hs, one_mulVec] using h
  simp only [supported_iff, ← mulVec_mulVec]
  constructor
  · intro h x hx
    have heq : Uᴴ *ᵥ (U *ᵥ x) = x := by rw [mulVec_mulVec, hs, one_mulVec]
    have h' := h (U *ᵥ x) (by rw [heq, hx, mulVec_zero])
    rw [heq] at h'
    exact hinj _ h'
  · intro h x hx
    rw [h _ (hinj _ hx), mulVec_zero]

private theorem coreRelative_conj {A B U : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hU : U ∈ unitary (Matrix n n ℂ)) : coreRelative (U * A * Uᴴ) (U * B * Uᴴ) = coreRelative A B := by
  let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) u
  have hmap (M : Matrix n n ℂ) (hM : M.IsHermitian) :
      cfc Real.log (φ M) = φ (cfc Real.log M) := by
    exact (φ.toStarAlgHom.map_cfc _ M (M.finite_real_spectrum.continuousOn _)
      φ.toStarAlgHom.toAlgHom.toLinearMap.continuous_of_finiteDimensional hM.isSelfAdjoint
      (hM.isSelfAdjoint.map φ)).symm
  change coreRelative (φ A) (φ B) = coreRelative A B
  unfold coreRelative
  rw [hmap A hA, hmap B hB, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg Complex.re (trace_unitary hU _)

private theorem coreRelative_and_trace_blocks {k : Type} [Fintype k] [DecidableEq k]
    {A B : Matrix m m ℂ} {C D : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian) :
    relativeRaw (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) = relativeRaw A B + relativeRaw C D := by
  unfold relativeRaw
  rw [cfc_blocks _ hA hC, cfc_blocks _ hB hD]
  simp [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.add_apply]
  ring

private def pinched {k l : Type} (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂

private def flipDiag {k l : Type} [DecidableEq k] [DecidableEq l] : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  diagonal (Sum.elim (fun _ : k => 1) (fun _ : l => -1))

private theorem flipDiag_selfAdjoint {k l : Type} [DecidableEq k] [DecidableEq l] :
    (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ)ᴴ = flipDiag := by
  rw [flipDiag, diagonal_conjTranspose]
  congr 1
  funext i
  cases i <;> simp

private theorem flipDiag_unitary {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] :
    (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ) ∈ unitary (Matrix (k ⊕ l) (k ⊕ l) ℂ) := by
  have h : (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ) * flipDiag = 1 := by
    simp only [flipDiag, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      cases i <;> simp
    · simp [hij, Matrix.one_apply_ne]
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;>
    simpa only [star_eq_conjTranspose, flipDiag_selfAdjoint] using h

private theorem add_flip_eq {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : A + flipDiag * A * flipDiagᴴ = (2 : ℝ) • pinched A := by
  rw [flipDiag_selfAdjoint]
  unfold flipDiag
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Complex.real_smul]
  cases i <;> cases j <;> simp [pinched, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] <;> ring

private theorem supported_submatrix {A B : Matrix n n ℂ} (hB : B.PosSemidef)
    (hs : IsSupported A B) (f : m → n) :
    IsSupported (A.submatrix f f) (B.submatrix f f) := by
  classical
  let V : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id f
  have hv (M : Matrix n n ℂ) : M.submatrix f f = Vᴴ * M * V := by
    simp only [V, conjTranspose_submatrix, conjTranspose_one]
    have hl : (1 : Matrix n n ℂ).submatrix f id * M = M.submatrix f id := by
      simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        (one_submatrix_mul f (Equiv.refl n) M)
    rw [hl]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp, submatrix_submatrix,
      Function.comp_id] using (mul_submatrix_one (Equiv.refl n) f (M.submatrix f id)).symm
  rw [supported_iff, hv A, hv B]
  intro x hx
  have hq : star (V *ᵥ x) ⬝ᵥ (B *ᵥ (V *ᵥ x)) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hx, dotProduct_zero]
  have hB' := (hB.dotProduct_mulVec_zero_iff _).mp hq
  rw [← mulVec_mulVec, ← mulVec_mulVec, supported_iff.mp hs _ hB', mulVec_zero]

private theorem fromBlocks_supported {k l : Type} [Fintype k] [Fintype l] [DecidableEq k]
    [DecidableEq l] {A B : Matrix k k ℂ} {C D : Matrix l l ℂ}
    (h₁ : IsSupported A B) (h₂ : IsSupported C D) :
    IsSupported (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) := by
  simp only [supported_iff] at h₁ h₂ ⊢
  intro x hx
  have h₁' : B *ᵥ (x ∘ Sum.inl) = 0 := by
    funext i
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inl i)
  have h₂' : D *ᵥ (x ∘ Sum.inr) = 0 := by
    funext i
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inr i)
  funext i
  cases i with
  | inl i => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (h₁ _ h₁') i
  | inr i => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (h₂ _ h₂') i

private theorem relativeEntropy_inl {k l : Type} [Fintype k] [Fintype l] [DecidableEq k]
    [DecidableEq l] {A B : Matrix (k ⊕ l) (k ⊕ l) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A.toBlocks₁₁ B.toBlocks₁₁ ≤ finiteRelativeEntropy A B := by
  classical
  by_cases hs : IsSupported A B
  · have hs₁ : IsSupported A.toBlocks₁₁ B.toBlocks₁₁ := supported_submatrix hB hs Sum.inl
    have hs₂ : IsSupported A.toBlocks₂₂ B.toBlocks₂₂ := supported_submatrix hB hs Sum.inr
    have hp : IsSupported (pinched A) (pinched B) := fromBlocks_supported hs₁ hs₂
    let U : Matrix (k ⊕ l) (k ⊕ l) ℂ := flipDiag
    have hU : U ∈ unitary (Matrix (k ⊕ l) (k ⊕ l) ℂ) := flipDiag_unitary
    let sA : Bool → Matrix (k ⊕ l) (k ⊕ l) ℂ := fun t => if t then U * A * Uᴴ else A
    let sB : Bool → Matrix (k ⊕ l) (k ⊕ l) ℂ := fun t => if t then U * B * Uᴴ else B
    have hsA (t : Bool) : (sA t).PosSemidef := by
      cases t
      · exact hA
      · exact hA.mul_mul_conjTranspose_same U
    have hsB (t : Bool) : (sB t).PosSemidef := by
      cases t
      · exact hB
      · exact hB.mul_mul_conjTranspose_same U
    have hsum := relativeEntropy_sum_le Finset.univ sA sB (fun t _ => hsA t) (fun t _ => hsB t)
      (fun t _ => by cases t <;> simp [sA, sB, supported_conj_iff hU, hs])
    have hSA : ∑ t, sA t = (2 : ℝ) • pinched A := by
      simpa [Fintype.sum_bool, sA, U, add_comm] using add_flip_eq A
    have hSB : ∑ t, sB t = (2 : ℝ) • pinched B := by
      simpa [Fintype.sum_bool, sB, U, add_comm] using add_flip_eq B
    have hAs : (pinched A).IsHermitian := by
      have h₁ : A.toBlocks₁₁.IsHermitian := (hA.submatrix Sum.inl).isHermitian
      have h₂ : A.toBlocks₂₂.IsHermitian := (hA.submatrix Sum.inr).isHermitian
      simp [pinched, Matrix.IsHermitian, fromBlocks_conjTranspose, h₁.eq, h₂.eq]
    have hBs : (pinched B).IsHermitian := by
      have h₁ : B.toBlocks₁₁.IsHermitian := (hB.submatrix Sum.inl).isHermitian
      have h₂ : B.toBlocks₂₂.IsHermitian := (hB.submatrix Sum.inr).isHermitian
      simp [pinched, Matrix.IsHermitian, fromBlocks_conjTranspose, h₁.eq, h₂.eq]
    rw [hSA, hSB, relativeEntropy_eq_core (hAs.smul (by simp : star (2 : ℝ) = 2))
      ((supported_scale (by norm_num : (2 : ℝ) ≠ 0)).mpr hp),
      coreRelative_scale hAs hBs hp (by norm_num)] at hsum
    simp only [Fintype.sum_bool, sA, sB, Bool.false_eq_true, if_false, if_true] at hsum
    rw [relativeEntropy_eq_core hA.isHermitian hs,
      relativeEntropy_eq_core (isHermitian_mul_mul_conjTranspose U hA.isHermitian)
        ((supported_conj_iff hU).mpr hs), coreRelative_conj hA.isHermitian hB.isHermitian hU,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum
    have tr_pinched (X : Matrix (k ⊕ l) (k ⊕ l) ℂ) : (pinched X).trace = X.trace := by
      simp [pinched, trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    have hdiff : relativeRaw (pinched A) (pinched B) ≤ relativeRaw A B := by
      simp only [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re,
        tr_pinched]
      simp only [coreRelative, Matrix.trace_sub, Complex.sub_re] at hsum
      linarith
    have hadd := coreRelative_and_trace_blocks (hA.submatrix Sum.inl).isHermitian
      (hB.submatrix Sum.inl).isHermitian (hA.submatrix Sum.inr).isHermitian (hB.submatrix Sum.inr).isHermitian
    have hneg := relativeRaw_nonneg (hA.submatrix Sum.inr) (hB.submatrix Sum.inr) hs₂
    simp only [finiteRelativeEntropy, show _ ≤ _ from hs₁, show _ ≤ _ from hs, if_pos]
    apply ENNReal.ofReal_le_ofReal
    exact (le_add_of_nonneg_right hneg).trans (hadd.symm.le.trans hdiff)
  · simp [finiteRelativeEntropy, IsSupported] at hs ⊢
    simp [hs]

private theorem relativeEntropy_reindex {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (e : m ≃ n) :
    finiteRelativeEntropy (A.submatrix e e) (B.submatrix e e) = finiteRelativeEntropy A B := by
  classical
  let φ : Matrix n n ℂ →⋆ₐ[ℝ] Matrix m m ℂ :=
    { (reindexAlgEquiv ℝ ℂ e.symm).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e.symm e.symm M).symm }
  change finiteRelativeEntropy (φ A) (φ B) = _
  have hs : IsSupported (φ A) (φ B) ↔ IsSupported A B := by
    simp only [supported_iff]
    change (∀ x, B.submatrix e e *ᵥ x = 0 → A.submatrix e e *ᵥ x = 0) ↔ _
    simp only [submatrix_mulVec_equiv]
    constructor
    · intro h x hx
      have hx' := h (x ∘ e) (by simp [Function.comp_assoc, hx])
      exact (e.surjective.injective_comp_right) (by simpa [Function.comp_assoc] using hx')
    · intro h x hx
      rw [h _ (e.surjective.injective_comp_right (by simpa using hx))]
      rfl
  have hc (M : Matrix n n ℂ) (hM : M.IsHermitian) : cfc Real.log (φ M) = φ (cfc Real.log M) :=
    (φ.map_cfc _ M (M.finite_real_spectrum.continuousOn _)
      φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hM.isSelfAdjoint
      (hM.isSelfAdjoint.map φ)).symm
  unfold finiteRelativeEntropy
  change (if IsSupported (φ A) (φ B) then _ else _) = (if IsSupported A B then _ else _)
  have htr (X : Matrix n n ℂ) : (φ X).trace = X.trace := by
    change (∑ i : m, X (e i) (e i)) = ∑ i : n, X i i
    exact e.sum_comp fun i => X i i
  have he : (φ A * φ (cfc Real.log A) - φ A * φ (cfc Real.log B) + φ B - φ A).trace =
      (A * cfc Real.log A - A * cfc Real.log B + B - A).trace := by
    simpa only [map_mul, map_sub, map_add] using htr (A * cfc Real.log A - A * cfc Real.log B + B - A)
  rw [hs, hc A hA, hc B hB, he]

private theorem relativeEntropy_compress {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (f : m → n) (hf : Function.Injective f) :
    finiteRelativeEntropy (A.submatrix f f) (B.submatrix f f) ≤ finiteRelativeEntropy A B := by
  classical
  let e : (m ⊕ {i : n // i ∉ Set.range f}) ≃ n :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have hl (i : m) : e (Sum.inl i) = f i := rfl
  have hm := relativeEntropy_inl (hA.submatrix e) (hB.submatrix e)
  rw [relativeEntropy_reindex hA.isHermitian hB.isHermitian e] at hm
  have he (X : Matrix n n ℂ) : (X.submatrix e e).toBlocks₁₁ = X.submatrix f f := by
    ext i j
    simp [Matrix.toBlocks₁₁, hl]
  rwa [he, he] at hm

end RelativeCompression

open RadiusFiniteContinuity (fre_val fre_lsc)

/-! ### Finite ensembles and the information-radius center -/

private structure Ensemble {I : Type} (A : Set (State I)) where
  n : ℕ
  signal : Fin n → State I
  weight : Fin n → ℝ≥0
  normalized : ∑ i, weight i = 1
  valid : ∀ i, signal i ∈ A

private def Ensemble.law {I : Type} {A : Set (State I)} (e : Ensemble A) : Measure (State I) :=
  ∑ i, (e.weight i : ℝ≥0∞) • Measure.dirac (e.signal i)

private theorem Ensemble.prob {I : Type} {A : Set (State I)} (e : Ensemble A) :
    IsProbabilityMeasure e.law := by
  constructor
  simp [Ensemble.law, ← ENNReal.ofNNReal_finsetSum, e.normalized]

private theorem Ensemble.support {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    e.law.support ⊆ Set.range e.signal := by
  let := state_t1 (I := I)
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  change ∀ᵐ x ∂e.law, x ∈ Set.range e.signal
  unfold Ensemble.law
  rw [ae_finsetSum_measure_iff]
  intro i _
  exact Measure.ae_smul_measure (by simp : ∀ᵐ x ∂Measure.dirac (e.signal i), x ∈ Set.range e.signal) _

private theorem Ensemble.onA {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    FiniteEnsembleOn ⟨e.law, e.prob⟩ A :=
  ⟨(Set.finite_range _).subset e.support, e.support.trans (Set.range_subset_iff.mpr e.valid)⟩

private theorem law_integral {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A)
    (f : State I → ℂ) : ∫ x, f x ∂e.law = ∑ i, (e.weight i : ℝ) • f (e.signal i) := by
  let := state_t1 (I := I)
  rw [Ensemble.law, integral_finsetSum_measure]
  · simp [NNReal.smul_def]
  · intro i _
    by_cases hi : e.weight i = 0
    · simp [hi]
    · exact (integrable_smul_measure (by simpa using hi) ENNReal.coe_ne_top).2
        (integrable_dirac (by simp))

private theorem law_lintegral {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A)
    (f : State I → ℝ≥0∞) : ∫⁻ x, f x ∂e.law = ∑ i, (e.weight i : ℝ≥0∞) * f (e.signal i) := by
  let := state_t1 (I := I)
  rw [Ensemble.law, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private def Ensemble.avg {I : Type} {A : Set (State I)} (e : Ensemble A) : Matrix I I ℂ :=
  ∑ i, (e.weight i : ℝ) • (e.signal i).coefficients

private theorem Ensemble.mean_eq {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    meanCoefficients e.law = e.avg := by
  ext i j
  simpa [meanCoefficients, Ensemble.avg, Matrix.sum_apply] using
    law_integral e (fun x => x.coefficients i j)

private theorem ensemble_of_measure {I : Type} [Countable I] {A : Set (State I)}
    (mu : MeasureTheory.ProbabilityMeasure (State I)) (hmu : FiniteEnsembleOn mu A) :
    ∃ e : Ensemble A, e.law = (mu : Measure (State I)) := by
  let := state_t1 (I := I)
  let := state_secondCountable (I := I)
  let s := (show (mu : Measure (State I)).support.Finite from hmu.1).toFinset
  have hs : (s : Set (State I)) = (mu : Measure (State I)).support := hmu.1.coe_toFinset
  have hm : (mu : Measure (State I)) = ∑ x ∈ s, (mu : Measure (State I)) {x} • Measure.dirac x :=
    Measure.ae_mem_finset_iff.mp (show ∀ᵐ x ∂(mu : Measure (State I)), x ∈ (s : Set (State I)) by
      rw [hs]
      exact (mu : Measure (State I)).support_mem_ae)
  let equiv : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let signal : Fin s.card → State I := fun k => (equiv.symm k).val
  let weight : Fin s.card → ℝ≥0 := fun k => ((mu : Measure (State I)) {signal k}).toNNReal
  have hw (k) : (weight k : ℝ≥0∞) = (mu : Measure (State I)) {signal k} :=
    ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hsum : (∑ k, (weight k : ℝ≥0∞) • Measure.dirac (signal k)) = (mu : Measure (State I)) := by
    simp_rw [hw]
    calc
      _ = ∑ x : s, (mu : Measure (State I)) {x.val} • Measure.dirac x.val := equiv.symm.sum_comp _
      _ = _ := (Finset.sum_coe_sort s (fun x => (mu : Measure (State I)) {x} • Measure.dirac x)).trans hm.symm
  have hn : (∑ k, weight k) = 1 := by
    apply ENNReal.coe_injective
    change ((∑ k, weight k : ℝ≥0) : ℝ≥0∞) = 1
    rw [ENNReal.ofNNReal_finsetSum]
    have h := congrArg (fun m : Measure (State I) => m Set.univ) hsum
    simpa only [Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, measure_univ] using h
  refine ⟨⟨s.card, signal, weight, hn, fun k => hmu.2 ?_⟩, hsum⟩
  rw [← hs]
  exact (equiv.symm k).property

private def Ensemble.info {I : Type} {A : Set (State I)} (e : Ensemble A) : ℝ≥0∞ :=
  ∑ i, (e.weight i : ℝ≥0∞) *
    QAlgorithms.Papers.Independent.Frontier18.P07.extendedRelativeEntropyNats (e.signal i).coefficients e.avg

private theorem Ensemble.info_eq {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    measureHolevo e.law = e.info := by
  unfold measureHolevo Ensemble.info
  rw [e.mean_eq, law_lintegral]

private theorem capacity_eq_ensembles {I : Type} [Countable I] (A : Set (State I)) :
    setChiCapacity A = ⨆ e : Ensemble A, e.info := by
  apply le_antisymm
  · refine iSup_le fun mu => ?_
    obtain ⟨e, he⟩ := ensemble_of_measure mu.val mu.property
    rw [← he, e.info_eq]
    exact le_iSup _ e
  · refine iSup_le fun e => ?_
    rw [← e.info_eq]
    exact le_iSup (fun mu : {mu : ProbabilityMeasure (State I) // FiniteEnsembleOn mu A} =>
      measureHolevo (mu.val : Measure (State I))) ⟨⟨e.law, e.prob⟩, e.onA⟩
private def PSDForms {T : Type} (X : Matrix T T ℂ) : Prop :=
  ∀ (s : Finset T) (z : T → ℂ), (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re

private lemma psd_diag {T : Type} {M : Matrix T T ℂ} (hM : PSDForms M) (i : T) :
    (M i i).im = 0 ∧ 0 ≤ (M i i).re := by
  have := hM {i} (fun _ => 1)
  simpa using this

private theorem compress_psd {I : Type} (s : Finset I) {M : Matrix I I ℂ}
    (hM : PSDForms M) : (compress s M).PosSemidef := compression_pos hM s

private theorem finiteD_compress_mono {I : Type} {s t : Finset I} (hst : s ⊆ t)
    {X Y : Matrix I I ℂ} (hX : PSDForms X) (hY : PSDForms Y) :
    finiteRelativeEntropy (compress s X) (compress s Y) ≤
      finiteRelativeEntropy (compress t X) (compress t Y) := by
  let f : s → t := fun i => ⟨i.val, hst i.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun i : t => i.val) h)
  exact relativeEntropy_compress (compress_psd t hX) (compress_psd t hY) f hf

private theorem compress_tendsto {I : Type} (s : Finset I) {M : ℕ → Matrix I I ℂ} {X : Matrix I I ℂ}
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (X i j))) :
    Tendsto (fun n => compress s (M n)) atTop (𝓝 (compress s X)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i.val j.val

private theorem extendedD_lsc {I : Type} {X Y : ℕ → Matrix I I ℂ} {A B : Matrix I I ℂ}
    (hX : ∀ n, PSDForms (X n)) (hY : ∀ n, PSDForms (Y n))
    (hA : PSDForms A) (hB : PSDForms B)
    (htX : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (A i j)))
    (htY : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (B i j))) :
    extendedRelativeEntropyNats A B ≤ liminf (fun n => extendedRelativeEntropyNats (X n) (Y n)) atTop := by
  refine iSup_le fun s => (fre_lsc (fun n => compress_psd s (hX n)) (fun n => compress_psd s (hY n))
    (compress_psd s hA) (compress_psd s hB) (compress_tendsto s htX) (compress_tendsto s htY)).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun n => le_iSup (fun t =>
    finiteRelativeEntropy (compress t (X n)) (compress t (Y n))) s)

private theorem extendedD_tendsto {I : Type} (A B : Matrix I I ℂ)
    (hA : PSDForms A) (hB : PSDForms B) :
    Tendsto (fun s : Finset I => finiteRelativeEntropy (compress s A) (compress s B))
      atTop (𝓝 (extendedRelativeEntropyNats A B)) :=
  tendsto_atTop_iSup fun _ _ h => finiteD_compress_mono h hA hB

private theorem finite_average_kernel {F K : Type} [Fintype F] [DecidableEq F] [Fintype K]
    {X : K → Matrix F F ℂ} {w : K → ℝ≥0}
    (hX : ∀ i, (X i).PosSemidef) {i : K} (hi : w i ≠ 0) :
    LinearMap.ker (∑ j, (w j : ℝ) • X j).mulVecLin ≤ LinearMap.ker (X i).mulVecLin := by
  intro v hv
  have hv0 : (∑ j, (w j : ℝ) • X j) *ᵥ v = 0 := hv
  change X i *ᵥ v = 0
  rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff (hX i)]
  have hz : star v ⬝ᵥ ((∑ j, (w j : ℝ) • X j) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul] at hz
  have hr := congrArg Complex.re hz
  simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
  have hp (j : K) := Complex.nonneg_iff.mp ((hX j).dotProduct_mulVec_nonneg v)
  have hterm (j : K) : 0 ≤ (w j : ℝ) * (star v ⬝ᵥ (X j *ᵥ v)).re :=
    mul_nonneg (w j).2 (hp j).1
  have hz' := Finset.single_le_sum (f := fun j => (w j : ℝ) * (star v ⬝ᵥ (X j *ᵥ v)).re)
    (fun j _ => hterm j) (Finset.mem_univ i)
  rw [hr] at hz'
  have hprod := hz'.antisymm (hterm i)
  have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact Complex.ext ((mul_eq_zero.mp hprod).resolve_left hwi) (hp i).2.symm

private theorem finiteD_donald {F K : Type} [Fintype F] [DecidableEq F] [Fintype K]
    (X : K → Matrix F F ℂ) (w : K → ℝ≥0) (Y : Matrix F F ℂ)
    (hX : ∀ i, (X i).PosSemidef) (hY : Y.PosSemidef) (hw : ∑ i, w i = 1)
    (hM : (∑ i, (w i : ℝ) • X i).PosSemidef) :
    (∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) (∑ j, (w j : ℝ) • X j)) +
      finiteRelativeEntropy (∑ j, (w j : ℝ) • X j) Y ≤
      ∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y := by
  classical
  let M : Matrix F F ℂ := ∑ i, (w i : ℝ) • X i
  change (∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) M) + finiteRelativeEntropy M Y ≤ _
  by_cases hbad : ∃ i, w i ≠ 0 ∧ ¬ LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (X i).mulVecLin
  · obtain ⟨i, hi, hk⟩ := hbad
    have ht : (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y = ⊤ := by
      simp [finiteRelativeEntropy, hk, ENNReal.mul_top, hi]
    have hbound := Finset.single_le_sum (f := fun i => (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) Y)
      (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [ht] at hbound
    rw [top_le_iff.mp hbound]
    exact le_top
  push Not at hbad
  have hKY : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    change M *ᵥ v = 0
    simp only [M, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [show X i *ᵥ v = 0 from hbad i hi hv, smul_zero]
  have rew (Z : K → Matrix F F ℂ) (hk : ∀ i, w i ≠ 0 →
      LinearMap.ker (Z i).mulVecLin ≤ LinearMap.ker (X i).mulVecLin)
      (hZ : ∀ i, (Z i).PosSemidef) :
      ∑ i, (w i : ℝ≥0∞) * finiteRelativeEntropy (X i) (Z i) =
        ENNReal.ofReal (∑ i, (w i : ℝ) * trD (X i) (Z i)) := by
    have hnon i : 0 ≤ (w i : ℝ) * trD (X i) (Z i) := by
      by_cases hi : w i = 0
      · simp [hi]
      exact mul_nonneg (w i).2 (trD_nonneg (hX i) (hZ i) (hk i hi))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnon i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · rw [ENNReal.ofReal_mul (p := (w i : ℝ)) (q := trD (X i) (Z i)) (w i).2]
      simp [ENNReal.ofReal_coe_nnreal, finiteRelativeEntropy, hk i hi, trD]
  have hnonM : 0 ≤ trD M Y := trD_nonneg hM hY hKY
  have hnonSum : 0 ≤ ∑ i, (w i : ℝ) * trD (X i) M := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    exact mul_nonneg (w i).2 (trD_nonneg (hX i) hM (finite_average_kernel hX hi))
  rw [rew (fun _ => M) (fun _ hi => finite_average_kernel hX hi) (fun _ => hM),
    show finiteRelativeEntropy M Y = ENNReal.ofReal (trD M Y) by simp [finiteRelativeEntropy, hKY, trD],
    rew (fun _ => Y) hbad (fun _ => hY), ← ENNReal.ofReal_add hnonSum hnonM]
  apply ENNReal.ofReal_le_ofReal
  have hwr : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  have trMul (Z : Matrix F F ℂ) : (M * Z).trace.re = ∑ i, (w i : ℝ) * (X i * Z).trace.re := by
    simp only [M, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have sumConst (a : ℝ) : (∑ i, (w i : ℝ) * a) = a := by rw [← Finset.sum_mul, hwr, one_mul]
  simp only [trD, fre_val, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← trMul, sumConst]
  ring_nf
  exact le_rfl

private theorem extendedD_donald {I K : Type} [Fintype K]
    (X : K → Matrix I I ℂ) (w : K → ℝ≥0) (Y : Matrix I I ℂ)
    (hX : ∀ i, PSDForms (X i)) (hY : PSDForms Y) (hw : ∑ i, w i = 1)
    (hM : PSDForms (∑ i, (w i : ℝ) • X i)) :
    (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) (∑ j, (w j : ℝ) • X j)) +
      extendedRelativeEntropyNats (∑ j, (w j : ℝ) • X j) Y ≤
      ∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) Y := by
  let M : Matrix I I ℂ := ∑ i, (w i : ℝ) • X i
  change (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) M) +
    extendedRelativeEntropyNats M Y ≤ _
  have hcont (Z : Matrix I I ℂ) (hZ : PSDForms Z) :
      Tendsto (fun s : Finset I => ∑ i, (w i : ℝ≥0∞) *
        finiteRelativeEntropy (compress s (X i)) (compress s Z)) atTop
        (𝓝 (∑ i, (w i : ℝ≥0∞) * extendedRelativeEntropyNats (X i) Z)) := by
    exact tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul (extendedD_tendsto _ _ (hX i) hZ)
      (Or.inr ENNReal.coe_ne_top)
  refine le_of_tendsto_of_tendsto' ((hcont M hM).add (extendedD_tendsto _ _ hM hY)) (hcont Y hY) fun s => ?_
  have hs : compress s M = ∑ j, (w j : ℝ) • compress s (X j) := by
    ext i j
    simp [M, compress, Matrix.sum_apply, Matrix.smul_apply]
  have hd := finiteD_donald (fun i => compress s (X i)) w (compress s Y)
    (fun i => compress_psd s (hX i)) (compress_psd s hY) hw (hs ▸ compress_psd s hM)
  simpa only [← hs] using hd

private theorem psdForms_weighted {I K : Type} [Fintype K] (X : K → Matrix I I ℂ)
    (w : K → ℝ≥0) (hX : ∀ k, PSDForms (X k)) :
    PSDForms (∑ k, (w k : ℝ) • X k) := by
  intro s z
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * (∑ k, (w k : ℝ) • X k) i j * z j) =
      ∑ k, (w k : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * X k i j * z j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ i ∈ s, ∑ k, ∑ j ∈ s, star (z i) * (↑(w k : ℝ) * X k i j) * z j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i ∈ s, ∑ j ∈ s, star (z i) * (↑(w k : ℝ) * X k i j) * z j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

  rw [h, Complex.im_sum, Complex.re_sum]
  constructor
  · exact Finset.sum_eq_zero fun k _ => by
      change ((↑(w k : ℝ) : ℂ) * _).im = 0
      rw [Complex.im_ofReal_mul, (hX k s z).1, mul_zero]
  · exact Finset.sum_nonneg fun k _ => by
      change 0 ≤ ((↑(w k : ℝ) : ℂ) * _).re
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (w k).2 (hX k s z).2

private theorem density_weighted {I K : Type} [Countable I] [Fintype K]
    (rho : K → State I) (w : K → ℝ≥0) (hw : ∑ k, w k = 1) :
    IsDensity (∑ k, (w k : ℝ) • (rho k).coefficients) := by
  let M := ∑ k, (w k : ℝ) • (rho k).coefficients
  have hP : PSDForms M := psdForms_weighted _ w fun i => (rho i).density.2.1
  have hdiag : HasSum (fun i => (M i i).re) 1 := by
    have hterm (k : K) : HasSum (fun i => (w k : ℝ) * ((rho k).coefficients i i).re) (w k : ℝ) := by
      have h := (rho k).density.2.2.1.hasSum
      rw [(rho k).density.2.2.2] at h
      simpa using h.mul_left (w k : ℝ)
    convert hasSum_sum (s := Finset.univ) (fun k _ => hterm k) using 1
    · ext i
      simp [M, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.re_sum]
    · exact_mod_cast hw.symm
  exact ⟨psd_traceClass (psd_of_quadratic hP) hdiag.summable, hP, hdiag.summable, hdiag.tsum_eq⟩

private def Ensemble.average {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) : State I :=
  ⟨e.avg, density_weighted e.signal e.weight e.normalized⟩

private theorem Ensemble.donald {I : Type} [Countable I] {A : Set (State I)}
    (e : Ensemble A) (sigma : State I) :
    e.info + stateRelativeEntropyNats e.average sigma ≤
      ∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) sigma :=
  extendedD_donald (fun i => (e.signal i).coefficients) e.weight sigma.coefficients
    (fun i => (e.signal i).density.2.1) sigma.density.2.1 e.normalized e.average.density.2.1

private theorem Ensemble.info_le_capacity {I : Type} [Countable I] {A : Set (State I)} (e : Ensemble A) :
    e.info ≤ setChiCapacity A := by
  rw [capacity_eq_ensembles]
  exact le_iSup _ e
private theorem stateRelativeEntropy_le_of_tendsto {I : Type} {rho sigma : ℕ → State I}
    {a b : State I} {bound : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : ∀ i j, Tendsto (fun n => (rho n).coefficients i j) atTop (𝓝 (a.coefficients i j)))
    (hb : ∀ i j, Tendsto (fun n => (sigma n).coefficients i j) atTop (𝓝 (b.coefficients i j)))
    (h : ∀ n, stateRelativeEntropyNats (rho n) (sigma n) ≤ bound n) (hlim : Tendsto bound atTop (𝓝 L)) :
    stateRelativeEntropyNats a b ≤ L := by
  have ht := extendedD_lsc (fun n => (rho n).density.2.1) (fun n => (sigma n).density.2.1)
    a.density.2.1 b.density.2.1 ha hb
  exact ht.trans ((liminf_le_liminf (Eventually.of_forall h)).trans_eq hlim.liminf_eq)

private theorem approx_ensembles {I : Type} [Countable I] {A : Set (State I)} (hA : A.Nonempty) :
    ∃ e : ℕ → Ensemble A, Tendsto (fun n => (e n).info) atTop (𝓝 (setChiCapacity A)) := by
  obtain ⟨rho, hrho⟩ := hA
  let e₀ : Ensemble A := ⟨1, fun _ => rho, fun _ => 1, by simp, fun _ => hrho⟩
  have hL : IsLUB (Set.range fun e : Ensemble A => e.info) (setChiCapacity A) := by
    rw [capacity_eq_ensembles, iSup]
    exact isLUB_sSup _
  obtain ⟨u, _, _, hlim, hu⟩ := hL.exists_seq_monotone_tendsto ⟨e₀.info, e₀, rfl⟩
  choose e he using hu
  exact ⟨e, hlim.congr fun n => (he n).symm⟩

private def Ensemble.mix {I : Type} {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) : Ensemble A where
  n := e.n + f.n
  signal := Fin.append e.signal f.signal
  weight := Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j)
  normalized := by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.mul_sum,
      e.normalized, f.normalized, mul_one, hab]
  valid i := by
    refine Fin.addCases ?_ ?_ i <;> intro j
    · simpa only [Fin.append_left] using e.valid j
    · simpa only [Fin.append_right] using f.valid j

private theorem Ensemble.mix_avg {I : Type} {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) :
    (e.mix f a b hab).avg = (a : ℝ) • e.avg + (b : ℝ) • f.avg := by
  change (∑ i : Fin (e.n + f.n), ((Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j) i : ℝ≥0) : ℝ) •
    (Fin.append e.signal f.signal i).coefficients) = (a : ℝ) • e.avg + (b : ℝ) • f.avg
  rw [Fin.sum_univ_add]
  simp only [Ensemble.avg, Fin.append_left, Fin.append_right, NNReal.coe_mul, mul_smul, Finset.smul_sum]

private theorem double_density {I : Type} [Countable I] (x y : State I)
    (a b : ℝ≥0) (hab : a + b = 1) : IsDensity ((a : ℝ) • x.coefficients + (b : ℝ) • y.coefficients) := by
  let rho : Fin 2 → State I := ![x, y]
  let w : Fin 2 → ℝ≥0 := ![a, b]
  have h := density_weighted rho w (by simpa [Fin.sum_univ_two, w] using hab)
  simpa [Fin.sum_univ_two, rho, w] using h

private theorem weighted_info_le_mix {I : Type} [Countable I] {A : Set (State I)} (e f : Ensemble A)
    (a b : ℝ≥0) (hab : a + b = 1) :
    (a : ℝ≥0∞) * (e.info + stateRelativeEntropyNats e.average (e.mix f a b hab).average) +
    (b : ℝ≥0∞) * (f.info + stateRelativeEntropyNats f.average (e.mix f a b hab).average) ≤ setChiCapacity A := by
  let m := (e.mix f a b hab).average
  refine (add_le_add (mul_le_mul_right (e.donald m) _) (mul_le_mul_right (f.donald m) _)).trans ?_
  change (a : ℝ≥0∞) * (∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) m) +
    (b : ℝ≥0∞) * (∑ j, (f.weight j : ℝ≥0∞) * stateRelativeEntropyNats (f.signal j) m) ≤ setChiCapacity A
  have heq : (e.mix f a b hab).info =
      (a : ℝ≥0∞) * (∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) m) +
      (b : ℝ≥0∞) * (∑ j, (f.weight j : ℝ≥0∞) * stateRelativeEntropyNats (f.signal j) m) := by
    change (∑ i : Fin (e.n + f.n),
      ((Fin.append (fun i => a * e.weight i) (fun j => b * f.weight j) i : ℝ≥0) : ℝ≥0∞) *
        stateRelativeEntropyNats (Fin.append e.signal f.signal i) m) = _
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ENNReal.coe_mul, mul_assoc, Finset.mul_sum]
  rw [← heq]
  exact (e.mix f a b hab).info_le_capacity

private theorem info_half_le {I : Type} [Countable I] {A : Set (State I)}
    (e f : Ensemble A) (hfin : setChiCapacity A < ⊤) :
    stateRelativeEntropyNats e.average (e.mix f (1/2) (1/2) (by norm_num)).average ≤
      2 * setChiCapacity A - (e.info + f.info) := by
  have h := weighted_info_le_mix e f (1/2) (1/2) (by norm_num)
  let m := (e.mix f (1/2) (1/2) (by norm_num)).average
  have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) * (e.info + stateRelativeEntropyNats e.average m) +
      ((1/2 : ℝ≥0) : ℝ≥0∞) * f.info ≤ setChiCapacity A := by
    exact (add_le_add le_rfl (mul_le_mul_right le_self_add _)).trans h
  rw [← mul_add] at hh
  have hh' := mul_le_mul_right hh (2 : ℝ≥0∞)
  rw [← mul_assoc, show (2 : ℝ≥0∞) * ((1/2 : ℝ≥0) : ℝ≥0∞) = 1 by exact_mod_cast (by norm_num : (2 : ℝ≥0) * (1/2 : ℝ≥0) = 1), one_mul] at hh'
  rw [add_right_comm] at hh'
  exact ENNReal.le_sub_of_add_le_left (ENNReal.add_ne_top.mpr
    ⟨(e.info_le_capacity.trans_lt hfin).ne, (f.info_le_capacity.trans_lt hfin).ne⟩) hh'

private theorem forms_of_entrywise_limit {I : Type} (u : ℕ → State I) (X : Matrix I I ℂ)
    (hconv : ∀ i j, Tendsto (fun n => (u n).coefficients i j) atTop (𝓝 (X i j))) :
    PSDForms X ∧ Summable (fun i => (X i i).re) ∧ (∑' i, (X i i).re) ≤ 1 := by
  have hP : PSDForms X := by
    intro s z
    have hterm (i j : I) : Tendsto (fun n => star (z i) * (u n).coefficients i j * z j) atTop
        (𝓝 (star (z i) * X i j * z j)) := ((hconv i j).const_mul _).mul_const _
    have ht := tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ => hterm i j
    have hclose : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    exact hclose.mem_of_tendsto ht (Eventually.of_forall fun n => (u n).density.2.1 s z)
  have hs (s : Finset I) : Tendsto (fun n => ∑ i ∈ s, ((u n).coefficients i i).re) atTop
      (𝓝 (∑ i ∈ s, (X i i).re)) :=
    tendsto_finsetSum s fun i _ => (Complex.continuous_re.tendsto _).comp (hconv i i)
  have hn (i : I) := (psd_diag hP i).2
  have hsum u₀ (s : Finset I) : (∑ i ∈ s, ((u u₀).coefficients i i).re) ≤ 1 := by
    rw [← (u u₀).density.2.2.2]
    exact (u u₀).density.2.2.1.sum_le_tsum _ (fun i _ => (psd_diag (u u₀).density.2.1 i).2)
  have hle (s : Finset I) : (∑ i ∈ s, (X i i).re) ≤ 1 := le_of_tendsto' (hs s) (fun n => hsum n s)
  exact ⟨hP, summable_of_sum_le hn hle, Real.tsum_le_of_sum_le hn hle⟩

private theorem extendedD_trace_lower {I : Type} {X Y : Matrix I I ℂ}
    (hX : PSDForms X) (hY : PSDForms Y)
    (hXsum : Summable (fun i => (X i i).re)) (hYsum : Summable (fun i => (Y i i).re))
    (k : ℝ) (hk : 0 < k) :
    ENNReal.ofReal (Real.log k * (∑' i, (X i i).re) + (1 - k) * ∑' i, (Y i i).re) ≤
      extendedRelativeEntropyNats X Y := by
  have hXT : Tendsto (fun s : Finset I => ∑ i ∈ s, (X i i).re) atTop (𝓝 (∑' i, (X i i).re)) := hXsum.hasSum
  have hYT : Tendsto (fun s : Finset I => ∑ i ∈ s, (Y i i).re) atTop (𝓝 (∑' i, (Y i i).re)) := hYsum.hasSum
  refine le_of_tendsto' (ENNReal.tendsto_ofReal ((hXT.const_mul _).add (hYT.const_mul _))) fun s => ?_
  change ENNReal.ofReal (Real.log k * mass s X + (1 - k) * mass s Y) ≤ _
  rw [← trace_compress s X, ← trace_compress s Y]
  exact (finiteD_trace_lower (compress_psd s hX) (compress_psd s hY) k hk).trans (le_iSup (fun t =>
    finiteRelativeEntropy (compress t X) (compress t Y)) s)

private def Ensemble.single {I : Type} {A : Set (State I)} (rho : State I) (hrho : rho ∈ A) : Ensemble A :=
  ⟨1, fun _ => rho, fun _ => 1, by simp, fun _ => hrho⟩

private theorem Ensemble.single_avg {I : Type} {A : Set (State I)} (rho : State I) (hrho : rho ∈ A) :
    (Ensemble.single rho hrho).avg = rho.coefficients := by
  change (∑ _i : Fin 1, (1 : ℝ) • rho.coefficients) = rho.coefficients
  rw [Fin.sum_univ_one, one_smul]

private theorem lsc_limit_le {I : Type} {X Y : ℕ → Matrix I I ℂ} {A B : Matrix I I ℂ}
    (hX : ∀ n, PSDForms (X n)) (hY : ∀ n, PSDForms (Y n))
    (hA : PSDForms A) (hB : PSDForms B)
    (htX : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (A i j)))
    (htY : ∀ i j, Tendsto (fun n => Y n i j) atTop (𝓝 (B i j)))
    (bound : ℕ → ℝ≥0∞) (L : ℝ≥0∞) (h : ∀ n, extendedRelativeEntropyNats (X n) (Y n) ≤ bound n)
    (hlim : Tendsto bound atTop (𝓝 L)) : extendedRelativeEntropyNats A B ≤ L := by
  exact (extendedD_lsc hX hY hA hB htX htY).trans
    ((liminf_le_liminf (Eventually.of_forall h)).trans_eq hlim.liminf_eq)

private theorem positive_mixing {I : Type} {X Y : Matrix I I ℂ}
    (hX : PSDForms X) (hY : PSDForms Y) (a b : ℝ≥0) :
    PSDForms ((a : ℝ) • X + (b : ℝ) • Y) := by
  let mats : Fin 2 → Matrix I I ℂ := ![X, Y]
  let w : Fin 2 → ℝ≥0 := ![a, b]
  have hp (i : Fin 2) : PSDForms (mats i) := by fin_cases i <;> assumption
  simpa [Fin.sum_univ_two, mats, w] using psdForms_weighted mats w hp

private theorem mix_trace {I : Type} (X Y : Matrix I I ℂ)
    (hX : Summable (fun i => (X i i).re)) (hY : Summable (fun i => (Y i i).re)) (a b : ℝ≥0) :
    let M := (a : ℝ) • X + (b : ℝ) • Y
    Summable (fun i => (M i i).re) ∧
      (∑' i, (M i i).re) = (a : ℝ) * (∑' i, (X i i).re) + (b : ℝ) * (∑' i, (Y i i).re) := by
  dsimp only
  have he : (fun i => (((a : ℝ) • X + (b : ℝ) • Y) i i).re) =
      (fun i => (a : ℝ) * (X i i).re + (b : ℝ) * (Y i i).re) := by
    funext i
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  rw [he]
  exact ⟨(hX.mul_left _).add (hY.mul_left _),
    ((hX.hasSum.mul_left _).add (hY.hasSum.mul_left _)).tsum_eq⟩

private theorem mix_entry_tendsto {I : Type} {X : Matrix I I ℂ} {A : ℕ → Matrix I I ℂ} (Y : Matrix I I ℂ)
    (hA : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (X i j))) (a b : ℝ≥0) (i j : I) :
    Tendsto (fun n => (((a : ℝ) • Y + (b : ℝ) • A n) i j)) atTop (𝓝 (((a : ℝ) • Y + (b : ℝ) • X) i j)) := by
  simpa only [Matrix.add_apply, Matrix.smul_apply] using
    (tendsto_const_nhds (x := (a : ℝ) • Y i j)).add ((hA i j).const_smul (b : ℝ))

set_option maxHeartbeats 1200000 in
private theorem normalized_limit {I : Type} [Countable I] {A : Set (State I)}
    (hfin : setChiCapacity A < ⊤) (f : ℕ → Ensemble A) (X : Matrix I I ℂ)
    (hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)))
    (hf : ∀ i j, Tendsto (fun n => (f n).avg i j) atTop (𝓝 (X i j)))
    (hPX : PSDForms X) (hsumX : Summable (fun i => (X i i).re))
    (hmass : (∑' i, (X i i).re) ≤ 1) : (∑' i, (X i i).re) = 1 := by
  apply hmass.antisymm
  by_contra! hlt
  let mass := (1 + ∑' i, (X i i).re) / 2
  have hm : mass < 1 := by dsimp [mass]; linarith
  obtain ⟨r, hr, hpos⟩ : ∃ r : ℝ, 0 < r ∧ 0 < Real.log r + (1 - r) * mass := by
    let r : ℝ := 1 + (1 - mass)
    have hr : 1 < r := by dsimp [r]; linarith
    have ht := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans hr)
    have hpos : 0 < 1 - r⁻¹ + (1 - r) * mass := by
      have hs : 0 < (1 - mass)^2 := sq_pos_of_pos (sub_pos.mpr hm)
      have hmul : 0 < r * (1 - r⁻¹ + (1 - r) * mass) := by
        rw [mul_add, mul_sub, mul_inv_cancel₀ (zero_lt_one.trans hr).ne', mul_one]
        dsimp [r] at *
        nlinarith [mul_pos (sub_pos.mpr hm) hs]
      exact pos_of_mul_pos_right hmul (zero_lt_one.trans hr).le
    exact ⟨r, zero_lt_one.trans hr, by linarith⟩
  let d := ENNReal.ofReal (Real.log r + (1 - r) * mass)
  have hd : 0 < d := ENNReal.ofReal_pos.mpr hpos
  have hlower (n : ℕ) : d ≤ 2 * setChiCapacity A - ((f n).info + setChiCapacity A) := by
    let Y : Matrix I I ℂ := (f n).avg
    let M : Matrix I I ℂ := ((1/2 : ℝ≥0) : ℝ) • Y + ((1/2 : ℝ≥0) : ℝ) • X
    have hPY : PSDForms Y := (f n).average.density.2.1
    have hPM : PSDForms M := positive_mixing hPY hPX _ _
    obtain ⟨hMs, hMt⟩ := mix_trace Y X (f n).average.density.2.2.1 hsumX (1/2) (1/2)
    have hMt' : (∑' i, (M i i).re) = mass := by
      rw [hMt, show (∑' i, (Y i i).re) = 1 from (f n).average.density.2.2.2]
      dsimp [mass]
      ring
    have htrace := extendedD_trace_lower hPY hPM (f n).average.density.2.2.1 hMs r hr
    rw [show (∑' i, (Y i i).re) = 1 from (f n).average.density.2.2.2, hMt', mul_one] at htrace
    refine htrace.trans (lsc_limit_le (fun _ => hPY)
      (fun m => ((f n).mix (f m) (1/2) (1/2) (by norm_num)).average.density.2.1)
      hPY hPM (fun _ _ => tendsto_const_nhds) ?_ _ _ (fun m => info_half_le (f n) (f m) hfin) ?_)
    · intro i j
      simpa only [Ensemble.average, Ensemble.mix_avg] using mix_entry_tendsto Y hf (1/2) (1/2) i j
    · exact ENNReal.Tendsto.sub tendsto_const_nhds ((tendsto_const_nhds (x := (f n).info)).add hfinfo)
        (Or.inl (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hfin.ne))
  have htl : Tendsto (fun n => 2 * setChiCapacity A - ((f n).info + setChiCapacity A)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 2 * setChiCapacity A))
      (hfinfo.add (tendsto_const_nhds (x := setChiCapacity A))) (Or.inl (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hfin.ne))
    simpa [two_mul] using h
  exact (not_le_of_gt hd) (ge_of_tendsto' htl hlower)

set_option maxHeartbeats 1200000 in
private theorem center_of_optimal_limit {I : Type} [Countable I] {A : Set (State I)}
    (hfin : setChiCapacity A < ⊤) (f : ℕ → Ensemble A) (omega : State I)
    (hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)))
    (hf : ∀ i j, Tendsto (fun n => (f n).avg i j) atTop (𝓝 (omega.coefficients i j))) :
    RadiusCenter A omega := by
  let X := omega.coefficients
  intro rho hrho
  let single := Ensemble.single rho hrho
  let b (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hb (n : ℕ) : b n ≠ 0 := by dsimp [b]; positivity
  let a (n : ℕ) : ℝ≥0 := 1 - b n
  have hb_le (n : ℕ) : b n ≤ 1 := by
    dsimp [b]
    exact div_le_one_of_le₀ (by simp) (by positivity)
  have hnorm (n : ℕ) : a n + b n = 1 := tsub_add_cancel_of_le (hb_le n)
  let mid (n : ℕ) : State I := ⟨(b n : ℝ) • rho.coefficients + (a n : ℝ) • (X : Matrix I I ℂ),
    double_density rho omega (b n) (a n) (by rw [add_comm]; exact hnorm n)⟩
  have hc (n : ℕ) : stateRelativeEntropyNats rho (mid n) ≤ setChiCapacity A := by
    let q := (b n : ℝ≥0∞)
    let p := (a n : ℝ≥0∞)
    have hq0 : q ≠ 0 := by simpa [q] using hb n
    have hqtop : q ≠ ⊤ := ENNReal.coe_ne_top
    let g (m : ℕ) := (single.mix (f m) (b n) (a n) (by rw [add_comm]; exact hnorm n)).average
    have hpq : p + q = 1 := by
      change ((a n : ℝ≥0∞) + (b n : ℝ≥0∞)) = 1
      exact_mod_cast hnorm n
    have hell (m : ℕ) : q * stateRelativeEntropyNats rho (g m) + p * (f m).info ≤ setChiCapacity A := by
      have hw := weighted_info_le_mix single (f m) (b n) (a n) (by rw [add_comm]; exact hnorm n)
      have hs : single.average = rho := by
        have he : single.average.coefficients = rho.coefficients := Ensemble.single_avg _ _
        exact state_ext he
      rw [hs] at hw
      refine le_trans ?_ hw
      exact add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul_right le_self_add _)
    have hlim : stateRelativeEntropyNats rho (mid n) ≤
        q⁻¹ * (setChiCapacity A - p * setChiCapacity A) := by
      refine stateRelativeEntropy_le_of_tendsto (rho := fun _ => rho) (sigma := g)
        (bound := fun m => q⁻¹ * (setChiCapacity A - p * (f m).info))
        (fun _ _ => tendsto_const_nhds) ?_ (fun m => ?_) ?_
      · intro i j
        have hs : single.avg = rho.coefficients := Ensemble.single_avg rho hrho
        simpa only [g, Ensemble.average, Ensemble.mix_avg, hs, mid, X] using
          mix_entry_tendsto rho.coefficients hf (b n) (a n) i j
      · have hpm : p * (f m).info ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ((f m).info_le_capacity.trans_lt hfin).ne
        have hle : q * stateRelativeEntropyNats rho (g m) ≤ setChiCapacity A - p * (f m).info :=
          ENNReal.le_sub_of_add_le_left hpm (by simpa only [add_comm] using hell m)
        have hscaled := mul_le_mul_right hle q⁻¹
        rw [ENNReal.inv_mul_cancel_left hq0 hqtop] at hscaled
        exact hscaled
      · refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inl hfin.ne))
          (Or.inr (ENNReal.inv_ne_top.mpr (by simpa [q] using hb n)))
        exact ENNReal.Tendsto.const_mul hfinfo (Or.inr ENNReal.coe_ne_top)
    have hscaled : p * setChiCapacity A + q * setChiCapacity A = setChiCapacity A := by
      rw [← add_mul, hpq, one_mul]
    have hcancel : setChiCapacity A - p * setChiCapacity A = q * setChiCapacity A := by
      calc
        _ = (p * setChiCapacity A + q * setChiCapacity A) - p * setChiCapacity A :=
          congrArg (fun t => t - p * setChiCapacity A) hscaled.symm
        _ = _ := ENNReal.add_sub_cancel_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne)
    rw [hcancel, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa [q] using hb n) ENNReal.coe_ne_top, one_mul] at hlim
    exact hlim
  refine stateRelativeEntropy_le_of_tendsto (rho := fun _ => rho) (sigma := mid)
    (fun _ _ => tendsto_const_nhds) ?_ hc tendsto_const_nhds
  intro i j
  have hbn : Tendsto (fun n => (b n : ℝ)) atTop (𝓝 0) := by
    simpa only [b, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  have han : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => (1 : ℝ) - (b n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbn
    refine ht.congr (fun n => ?_)
    simp only [a, NNReal.coe_sub (hb_le n), NNReal.coe_one]
  simpa only [mid, Matrix.add_apply, Matrix.smul_apply, one_smul, zero_smul, zero_add] using
    (hbn.smul_const (rho.coefficients i j)).add (han.smul_const (X i j))

set_option maxHeartbeats 1800000 in
private theorem center_exists {I : Type} [Countable I] (A : Set (State I)) (hA : A.Nonempty)
    (hfin : setChiCapacity A < ⊤) : ∃ omega : State I, RadiusCenter A omega := by
  obtain ⟨e, hinfo⟩ := approx_ensembles hA
  let K : Set (I → I → ℂ) := {X | ∀ i j, X i j ∈ Metric.closedBall 0 1}
  have hK : IsCompact K := by
    change IsCompact {X : I → I → ℂ | ∀ i, X i ∈ {x : I → ℂ | ∀ j, x j ∈ Metric.closedBall 0 1}}
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hmem (n : ℕ) : (e n).avg ∈ K := by
    change ∀ i j, (e n).avg i j ∈ Metric.closedBall (0 : ℂ) 1
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact fun i j => state_entry_le_one (e n).average i j
  obtain ⟨X, _, k, hk, hX⟩ := hK.tendsto_subseq hmem
  let f (n : ℕ) := e (k n)
  have hfinfo : Tendsto (fun n => (f n).info) atTop (𝓝 (setChiCapacity A)) := hinfo.comp hk.tendsto_atTop
  have hf (i j : I) : Tendsto (fun n => (f n).avg i j) atTop (𝓝 (X i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hX i) j
  obtain ⟨hPX, hsumX, hmass⟩ := forms_of_entrywise_limit (fun n => (f n).average) X hf
  have hfull := normalized_limit hfin f _ hfinfo hf hPX hsumX hmass
  let omega : State I := ⟨X, psd_traceClass (psd_of_quadratic hPX) hsumX, hPX, hsumX, hfull⟩
  exact ⟨omega, center_of_optimal_limit hfin f omega hfinfo hf⟩

/-! ### The normalized weak barycenter -/

private def boundedCoeff {I : Type} (i j : I) : BoundedContinuousFunction (State I) ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨fun rho => rho.coefficients i j,
    stateCoefficients_continuous i j⟩ 2 fun rho sigma => by
      simpa only [ContinuousMap.coe_mk, dist_zero_right] using
        (dist_triangle (rho.coefficients i j) 0 (sigma.coefficients i j)).trans
          (by rw [dist_zero_left, dist_zero_right]; linarith [state_entry_le_one rho i j,
            state_entry_le_one sigma i j])

private theorem coeff_integrable {I : Type} (mu : GeneralizedEnsemble I) (i j : I) :
    Integrable (fun rho : State I => rho.coefficients i j) (mu : Measure (State I)) :=
  (boundedCoeff i j).integrable _

private theorem mean_psd_forms {I : Type} (mu : GeneralizedEnsemble I) :
    PSDForms (meanCoefficients (mu : Measure (State I))) := by
  intro s z
  let m := (mu : Measure (State I))
  let q (rho : State I) := ∑ i ∈ s, ∑ j ∈ s, star (z i) * rho.coefficients i j * z j
  have hInt (i j : I) : Integrable (fun rho : State I => star (z i) * rho.coefficients i j * z j) m :=
    ((coeff_integrable mu i j).const_mul _).mul_const _
  have hq : Integrable q m :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))
  have hLin : ∫ rho, q rho ∂m =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * meanCoefficients m i j * z j := by
    unfold q
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ (fun j _ => hInt i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hInt i j)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, integral_const_mul]; rfl
  rw [← hLin]
  change RCLike.im (∫ rho, q rho ∂m) = 0 ∧ 0 ≤ RCLike.re (∫ rho, q rho ∂m)
  rw [← integral_im hq, ← integral_re hq]
  exact ⟨by simp [show (fun rho => (q rho).im) = 0 from funext fun rho => (rho.density.2.1 s z).1],
    integral_nonneg fun rho => (rho.density.2.1 s z).2⟩

private theorem mean_trace {I : Type} [Countable I] (mu : GeneralizedEnsemble I) :
    HasSum (fun i => (meanCoefficients (mu : Measure (State I)) i i).re) 1 := by
  let m := (mu : Measure (State I))
  let f (i : I) (rho : State I) := (rho.coefficients i i).re
  have hf (i : I) : Integrable (f i) m := Complex.reCLM.integrable_comp (coeff_integrable mu i i)
  have hn (i : I) (rho : State I) : 0 ≤ f i rho := (psd_diag rho.density.2.1 i).2
  have hx (rho : State I) : (∑' i, f i rho) = 1 := rho.density.2.2.2
  have ht (rho : State I) : (∑' i, ‖f i rho‖ₑ) = 1 := by
    have hh : HasSum (fun i => f i rho) 1 := hx rho ▸ rho.density.2.2.1.hasSum
    have ht := (ENNReal.tendsto_ofReal hh : Tendsto (fun s : Finset I =>
      ENNReal.ofReal (∑ i ∈ s, f i rho)) atTop (𝓝 (ENNReal.ofReal 1)))
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i rho), ← Real.enorm_eq_ofReal (hn _ rho)] at ht
    have hsum : HasSum (fun i => ‖f i rho‖ₑ) (ENNReal.ofReal 1) := ht
    exact hsum.tsum_eq.trans ENNReal.ofReal_one
  have htop : (∑' i, ∫⁻ rho, ‖f i rho‖ₑ ∂m) ≠ ⊤ := by
    rw [← lintegral_tsum (fun i => (hf i).aestronglyMeasurable.aemeasurable.enorm)]
    simp [ht, m]
  have he (i : I) : (meanCoefficients m i i).re = ∫ rho, f i rho ∂m :=
    (integral_re (coeff_integrable mu i i)).symm
  have hsum (s : Finset I) : (∑ i ∈ s, ∫ rho, f i rho ∂m) ≤ 1 := by
    rw [← integral_finsetSum _ (fun i _ => hf i)]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => hf i))
      (integrable_const (1 : ℝ)) (fun rho =>
        (rho.density.2.2.1.sum_le_tsum s (fun i _ => hn i rho)).trans_eq (hx rho))
    simpa [m] using h
  have hSummable : Summable (fun i => ∫ rho, f i rho ∂m) :=
    summable_of_sum_le (fun i => integral_nonneg (hn i)) hsum
  change HasSum (fun i => (meanCoefficients m i i).re) 1
  rw [show (fun i => (meanCoefficients m i i).re) = (fun i => ∫ rho, f i rho ∂m) from funext he]
  convert hSummable.hasSum using 1
  rw [← integral_tsum (fun i => (hf i).aestronglyMeasurable) htop]
  simp [hx, m]

private def barycenter {I : Type} [Countable I] (mu : GeneralizedEnsemble I) : State I :=
  ⟨meanCoefficients (mu : Measure (State I)),
    psd_traceClass (psd_of_quadratic (mean_psd_forms mu)) (mean_trace mu).summable,
    mean_psd_forms mu, (mean_trace mu).summable, (mean_trace mu).tsum_eq⟩

private theorem continuous_mean_entry {I : Type} (i j : I) :
    Continuous (fun mu : GeneralizedEnsemble I => meanCoefficients (mu : Measure (State I)) i j) := by
  let f := boundedCoeff i j
  let fre : BoundedContinuousFunction (State I) ℝ := BoundedContinuousFunction.comp Complex.re Complex.reCLM.lipschitz f
  let fim : BoundedContinuousFunction (State I) ℝ := BoundedContinuousFunction.comp Complex.im Complex.imCLM.lipschitz f
  have hre := ProbabilityMeasure.continuous_integral_boundedContinuousFunction fre
  have him := ProbabilityMeasure.continuous_integral_boundedContinuousFunction fim
  have h := (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))
  refine h.congr ?_
  intro mu
  change Complex.ofReal (∫ rho, RCLike.re (rho.coefficients i j) ∂(mu : Measure (State I))) +
    Complex.ofReal (∫ rho, RCLike.im (rho.coefficients i j) ∂(mu : Measure (State I))) * Complex.I =
      meanCoefficients (mu : Measure (State I)) i j
  rw [integral_re (coeff_integrable mu i j), integral_im (coeff_integrable mu i j)]
  exact Complex.re_add_im _

private theorem probabilityAverage_coefficients {I : Type} [Countable I] (mu : GeneralizedEnsemble I) :
    (probabilityAverage mu).coefficients = meanCoefficients (mu : Measure (State I)) := by
  have hb : ∃ average : GeneralizedEnsemble I → State I,
      (∀ mu, HasAverage mu (average mu)) ∧ Continuous average := by
    refine ⟨barycenter, fun mu i j => ⟨coeff_integrable mu i j, rfl⟩, ?_⟩
    change @Continuous _ _ inferInstance
      (QAlgorithms.Papers.Independent.Dependency50.P33.stateTopology I) barycenter
    have h : @Continuous (GeneralizedEnsemble I) (State I) inferInstance
        (TopologicalSpace.induced State.coefficients (inferInstance : TopologicalSpace (Matrix I I ℂ)))
        barycenter := continuous_induced_rng.mpr
      (continuous_pi fun i => continuous_pi fun j => continuous_mean_entry i j)
    exact Eq.mp (congrArg (fun t => @Continuous (GeneralizedEnsemble I) (State I)
      inferInstance t barycenter) (state_induced (I := I)).symm) h
  rw [probabilityAverage, dif_pos hb]
  funext i j
  exact ((Classical.choose_spec hb).1 mu i j).2

/-! ### Pinsker for subnormalized finite compressions -/

namespace CompressedPinsker

open QAlgorithms (traceNorm)

/-- A strict rational lower bound for the scalar relative-entropy integrand. -/
private theorem scalarGap_pos {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    0 < x * Real.log x - x + 1 - (3 / 2 : ℝ) * (x - 1)^2 / (x + 2) := by
  let f (t : ℝ) := t * Real.log t - (5 / 2 : ℝ) * t + 7 - 27 / (2 * (t + 2))
  let g (t : ℝ) := Real.log t - 3 / 2 + 27 / (2 * (t + 2)^2)
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hd := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_const t (5 / 2 : ℝ)).mul (hasDerivAt_id t))
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul ((hasDerivAt_id t).add_const 2))
      (by dsimp; positivity)
    convert (hd.add_const 7).sub he using 1
    all_goals try rfl
    all_goals
      dsimp [g, f]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((t - 1)^2 * (t + 8) / (t * (t + 2)^3)) t := by
    have he := (hasDerivAt_const t (27 : ℝ)).div
      ((hasDerivAt_const t (2 : ℝ)).mul (((hasDerivAt_id t).add_const 2).pow 2))
      (by dsimp; positivity)
    convert ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2 : ℝ)).add he using 1
    all_goals try rfl
    all_goals
      dsimp [g]
      try field_simp [ht.ne', show t + 2 ≠ 0 by positivity]
      ring
  have hg1 : g 1 = 0 := by norm_num [g]
  have hf1 : f 1 = 0 := by norm_num [f]
  have hc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn g s :=
    fun t ht => (hg t (hs t ht)).continuousAt.continuousWithinAt
  have hfc (s : Set ℝ) (hs : ∀ t ∈ s, 0 < t) : ContinuousOn f s :=
    fun t ht => (hf t (hs t ht)).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) : 0 < deriv g t := by
    rw [(hg t ht).deriv]
    have hsq : 0 < (t - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hp : 0 < f x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn g (Set.Ioc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc ..) (hc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        exact fun t ht => hder t ht.1 ht.2.ne
      have hanti : StrictAntiOn f (Set.Ioc 0 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioc ..) (hfc _ fun _ h => h.1) ?_
        rw [interior_Ioc]
        intro t ht
        rw [(hf t ht.1).deriv, ← hg1]
        exact hmono ⟨ht.1, ht.2.le⟩ (by norm_num) ht.2
      rw [← hf1]
      exact hanti ⟨hx, hlt.le⟩ (by norm_num) hlt
    · have hmono : StrictMonoOn g (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        exact fun t ht => hder t (zero_lt_one.trans ht) (ne_of_gt ht)
      have hfmono : StrictMonoOn f (Set.Ici 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici ..) (hfc _ fun _ h => lt_of_lt_of_le zero_lt_one h) ?_
        rw [interior_Ici]
        intro t ht
        rw [(hf t (zero_lt_one.trans ht)).deriv, ← hg1]
        exact hmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr ht.le) ht
      rw [← hf1]
      exact hfmono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr hgt.le) hgt
  convert hp using 1
  dsimp [f]
  field_simp [show x + 2 ≠ 0 by positivity]
  ring

private theorem scalarGap {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : s = 0 → r = 0) :
    (r - s)^2 / (2 * ((r + 2 * s) / 3)) ≤ r * (Real.log r - Real.log s) - r + s := by
  by_cases heq : r = s
  · subst r
    simp
  have hs' : 0 < s := lt_of_le_of_ne hs (fun he => heq ((h he.symm).trans he))
  have hlt : (r - s)^2 / (2 * ((r + 2 * s) / 3)) <
      r * (Real.log r - Real.log s) - r + s := by
    by_cases hr0 : r = 0
    · subst r
      simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [sq_pos_of_pos hs']
    have hr' := lt_of_le_of_ne hr (Ne.symm hr0)
    have hne : r / s ≠ 1 := by rwa [ne_eq, div_eq_iff hs'.ne', one_mul]
    have hp := mul_pos hs' (scalarGap_pos (div_pos hr' hs') hne)
    rw [Real.log_div hr0 hs'.ne'] at hp
    have hden : 0 < r + 2 * s := by positivity
    have hden' : 0 < r / s + 2 := by positivity
    apply (div_lt_iff₀ (by positivity)).2
    have h' := mul_pos hden' hp
    field_simp [hs'.ne', hden'.ne'] at h'
    nlinarith only [h']
  exact hlt.le

/-- Weighted Cauchy–Schwarz with the affine denominator in `scalarGap`. -/
private theorem weighted_bound {k : Type*} [Fintype k] (r s : k → ℝ) (c e : k → ℂ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hsupp : ∀ i, s i = 0 → r i * Complex.normSq (c i) = 0)
    (he : ∑ i, ((r i + 2 * s i) / 3) * Complex.normSq (e i) ≤ 1) :
    let T := ∑ i, (r i - s i) * (c i * e i).re
    let D := ∑ i, (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
    T^2 / 2 ≤ D := by
  dsimp only
  let d (i : k) := (r i + 2 * s i) / 3
  let a (i : k) := |r i - s i| * ‖c i‖ / Real.sqrt (d i)
  let b (i : k) := Real.sqrt (d i) * ‖e i‖
  let q (i : k) := (r i - s i)^2 / d i * Complex.normSq (c i)
  let integrand (i : k) :=
    (r i * (Real.log (r i) - Real.log (s i)) - r i + s i) * Complex.normSq (c i)
  let t (i : k) := (r i - s i) * (c i * e i).re
  change (∑ i, t i)^2 / 2 ≤ ∑ i, integrand i
  have hd (i : k) : 0 ≤ d i := by dsimp [d]; linarith [hr i, hs i]
  have hdz (i : k) (h : d i = 0) : r i = s i := by
    dsimp [d] at h
    linarith [hr i, hs i]
  have hab (i : k) : |t i| ≤ a i * b i := by
    by_cases hz : d i = 0
    · simp [a, t, hdz i hz, hz]
    rw [show a i * b i = |r i - s i| * ‖c i * e i‖ by
      have hn := (Real.sqrt_pos.2 (lt_of_le_of_ne (hd i) (Ne.symm hz))).ne'
      unfold a b
      rw [norm_mul]
      field_simp [hn]]
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have ha (i : k) : a i ^ 2 = q i := by
    unfold a q
    rw [div_pow, mul_pow, sq_abs, Complex.sq_norm, Real.sq_sqrt (hd i), mul_div_right_comm]
  have hb (i : k) : b i ^ 2 = d i * Complex.normSq (e i) := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (hd i), Complex.sq_norm]
  have hT : (∑ i, t i)^2 ≤ ∑ i, q i := by
    have ht := (Finset.abs_sum_le_sum_abs t Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hab i)
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    simp only [ha, hb] at hc
    change (∑ i, a i * b i)^2 ≤ (∑ i, q i) * ∑ i, d i * Complex.normSq (e i) at hc
    have hq₀ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => by
      unfold q
      exact mul_nonneg (div_nonneg (sq_nonneg _) (hd i)) (Complex.normSq_nonneg _)
    have hle := hc.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hq₀)
    exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2 :
      (∑ i, t i)^2 ≤ (∑ i, a i * b i)^2).trans hle
  have hI (i : k) : q i / 2 ≤ integrand i := by
    by_cases hz : Complex.normSq (c i) = 0
    · have hc : c i = 0 := Complex.normSq_eq_zero.mp hz
      simp [q, integrand, hc]
    have hpos := lt_of_le_of_ne (Complex.normSq_nonneg (c i)) (Ne.symm hz)
    have hh := scalarGap (hr i) (hs i) (fun h => (mul_eq_zero.mp (hsupp i h)).resolve_right hz)
    have hq : q i / 2 = (r i - s i)^2 / (2 * d i) * Complex.normSq (c i) := by
      by_cases hz : d i = 0
      · simp [q, hz]
      unfold q
      field_simp [hz]
    rw [hq]
    exact mul_le_mul_of_nonneg_right hh hpos.le
  have hhalf : (∑ i, q i) / 2 = ∑ i, q i / 2 := by rw [Finset.sum_div]
  have hfirst : (∑ i, t i)^2 / 2 ≤ ∑ i, q i / 2 := by
    rw [← hhalf]
    exact div_le_div_of_nonneg_right hT (by norm_num)
  exact hfirst.trans (Finset.sum_le_sum fun i _ => hI i)

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

private theorem col_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem row_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private theorem unitary_mul_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X Y : Matrix n n ℂ) : (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
  calc
    _ = U * X * (star U * U) * Y * star U := by simp only [mul_assoc]
    _ = _ := by rw [(Unitary.mem_iff.mp hU).1, mul_one, mul_assoc U X Y]

/-- A unitary sign matrix realizes the trace norm of a Hermitian matrix. -/
private theorem traceNorm_sign {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ unitary (Matrix n n ℂ), traceNorm X = (X * S).trace.re := by
  let U := hX.eigenvectorUnitary
  let d := hX.eigenvalues
  let ε (x : ℝ) : ℝ := if x < 0 then -1 else 1
  let E := diagonal (fun i => (ε (d i) : ℂ))
  let S := (U : Matrix n n ℂ) * E * star (U : Matrix n n ℂ)
  have hE : star E = E := by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hEE : E * E = 1 := by
    rw [show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : d i < 0 <;> simp [ε, hi]
  have hEu : E ∈ unitary (Matrix n n ℂ) := Unitary.mem_iff.mpr (by rw [hE]; exact ⟨hEE, hEE⟩)
  refine ⟨S, (unitary _).mul_mem ((unitary _).mul_mem U.property hEu) (Unitary.star_mem U.property), ?_⟩
  have hspec : X = (U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) *
      star (U : Matrix n n ℂ) := hX.spectral_theorem
  have habs : cfc Real.sqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    rw [hX.eq, ← pow_two, ← cfc_pow_id (R := ℝ) X 2 hX.isSelfAdjoint,
      ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hX.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (by fun_prop)]
    congr 1
    funext x
    exact Real.sqrt_sq_eq_abs x
  have hprod : X * S = (U : Matrix n n ℂ) * diagonal (fun i => ((|d i| : ℝ) : ℂ)) *
      star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hspec]
    unfold S
    rw [unitary_mul_conj U.property, show E = diagonal (fun i => (ε (d i) : ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal]
    apply congrArg (fun v : n → ℂ => (U : Matrix n n ℂ) * diagonal v * star (U : Matrix n n ℂ))
    funext i
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases hi : d i < 0 <;> simp [ε, hi, abs_of_neg, abs_of_nonneg, le_of_not_gt]
  rw [traceNorm, habs, spectral_cfc hX, hprod]

private theorem trace_mixed {U V : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (r s : n → ℝ) (S : Matrix n n ℂ) :
    (((U * diagonal (fun i => (r i : ℂ)) * star U) -
      (V * diagonal (fun i => (s i : ℂ)) * star V)) * S).trace.re =
      ∑ i, ∑ j, (r i - s j) * (((star U * V) i j) * ((star V * S * U) j i)).re := by
  let R := diagonal (fun i => (r i : ℂ))
  let Q := diagonal (fun i => (s i : ℂ))
  let X := U * R * star U - V * Q * star V
  let C := star U * V
  let E := star V * S * U
  have h : X * S = U * ((star U * X * V) * E) * star U := by
    unfold E
    calc
      _ = (U * star U) * X * (V * star V) * S * (U * star U) := by
        rw [(Unitary.mem_iff.mp hU).2, (Unitary.mem_iff.mp hV).2]
        simp
      _ = _ := by simp only [mul_assoc]
  have hX : star U * X * V = R * C - C * Q := by
    unfold X C
    rw [mul_sub, sub_mul]
    calc
      _ = (star U * U) * R * (star U * V) - (star U * V) * Q * (star V * V) := by
        simp only [mul_assoc]
      _ = _ := by rw [(Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hV).1, one_mul, mul_one]
  change (X * S).trace.re = ∑ i, ∑ j, (r i - s j) * (C i j * E j i).re
  rw [h, trace_unitary hU, hX]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, show R = diagonal (fun i => (r i : ℂ)) from rfl,
    show Q = diagonal (fun j => (s j : ℂ)) from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (C i j), ← sub_mul, ← Complex.ofReal_sub, mul_assoc, Complex.mul_re]
  simp

private theorem diag_in_basis {U V : Matrix n n ℂ} {A : Matrix n n ℂ} {r : n → ℝ}
    (hA : A = U * diagonal (fun i => (r i : ℂ)) * star U) (j : n) :
    ((star V * A * V) j j).re = ∑ i, r i * Complex.normSq ((star U * V) i j) := by
  let C := star U * V
  have h : star V * A * V = star C * diagonal (fun i => (r i : ℂ)) * C := by
    rw [hA]
    simp only [C, star_mul, star_star, mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  change ((starRingEnd ℂ (C i j) * (r i : ℂ)) * C i j).re = _
  rw [mul_comm _ (r i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem trace_rotate (U X Y : Matrix n n ℂ) :
    (star U * X * U * Y).trace = (X * (U * Y * star U)).trace := by
  calc
    _ = (star U * (X * (U * Y))).trace := by simp only [mul_assoc]
    _ = ((X * (U * Y)) * star U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

omit [DecidableEq n] in
private theorem sum_row_weight {k : Type*} [Fintype k] (f : n → ℝ) (w : n × k → ℝ)
    (hw : ∀ i, ∑ j, w (i, j) = 1) : ∑ p, f p.1 * w p = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]

omit [DecidableEq n] in
private theorem sum_col_weight {k : Type*} [Fintype k] (f : k → ℝ) (w : n × k → ℝ)
    (hw : ∀ j, ∑ i, w (i, j) = 1) : ∑ p, f p.2 * w p = ∑ j, f j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_one]

/-- The natural-log bound for positive matrices of trace at most one. -/
private theorem pinskerNats (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρle : ρ.trace.re ≤ 1) (hσle : σ.trace.re ≤ 1) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    traceNorm (ρ - σ) ^ 2 / 2 ≤
      (ρ * cfc Real.log ρ - ρ * cfc Real.log σ + σ - ρ).trace.re := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let r := hρ.isHermitian.eigenvalues
  let s := hσ.isHermitian.eigenvalues
  have hU : U ∈ unitary (Matrix n n ℂ) := hρ.isHermitian.eigenvectorUnitary.property
  have hV : V ∈ unitary (Matrix n n ℂ) := hσ.isHermitian.eigenvectorUnitary.property
  have hρform : ρ = U * diagonal (fun i => (r i : ℂ)) * star U := hρ.isHermitian.spectral_theorem
  have hσform : σ = V * diagonal (fun j => (s j : ℂ)) * star V := hσ.isHermitian.spectral_theorem
  have hr : ∀ i, 0 ≤ r i := hρ.eigenvalues_nonneg
  have hs : ∀ j, 0 ≤ s j := hσ.eigenvalues_nonneg
  have hrtrace : (∑ i, r i) = ρ.trace.re := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    change ρ.trace.re = (∑ i, (r i : ℂ)).re at h
    simpa only [Complex.re_sum, Complex.ofReal_re] using h.symm
  have hstrace : (∑ j, s j) = σ.trace.re := by
    have h := congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues
    change σ.trace.re = (∑ i, (s i : ℂ)).re at h
    simpa only [Complex.re_sum, Complex.ofReal_re] using h.symm
  let C := star U * V
  let w (ij : n × n) := Complex.normSq (C ij.1 ij.2)
  have hC : C ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have hrow (i : n) : ∑ j, w (i, j) = 1 := row_normSq hC i
  have hcol (j : n) : ∑ i, w (i, j) = 1 := col_normSq hC j
  have hsupp (ij : n × n) (hj : s ij.2 = 0) : r ij.1 * w ij = 0 := by
    let v : n → ℂ := ⇑(hσ.isHermitian.eigenvectorBasis ij.2)
    have hv : v ∈ LinearMap.ker σ.mulVecLin := by
      change σ *ᵥ v = 0
      rw [hσ.isHermitian.mulVec_eigenvectorBasis ij.2]
      change s ij.2 • v = 0
      rw [hj, zero_smul]
    have hρv : ρ *ᵥ v = 0 := hker hv
    have hUv : (star U * ρ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
    have hrot : star U * ρ = diagonal (fun i => (r i : ℂ)) * star U := by
      rw [hρform, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]
    have hvform : V *ᵥ Pi.single ij.2 (1 : ℂ) = v :=
      hσ.isHermitian.eigenvectorUnitary_mulVec ij.2
    rw [hrot, ← hvform, Matrix.mulVec_mulVec, mul_assoc, Matrix.mulVec_single_one] at hUv
    have hcoord : (r ij.1 : ℂ) * C ij.1 ij.2 = 0 := by
      simpa only [Matrix.col_apply, Matrix.diagonal_mul, Pi.zero_apply] using congrFun hUv ij.1
    rcases mul_eq_zero.mp hcoord with h | h
    · exact mul_eq_zero.mpr (Or.inl (Complex.ofReal_eq_zero.mp h))
    · simp [w, h]
  have hlogρ : (ρ * cfc Real.log ρ).trace.re =
      ∑ i, r i * Real.log (r i) := by
    rw [← cfc_xlogx ρ hρ.isHermitian, spectral_cfc hρ.isHermitian]
    change (U * diagonal (fun i => ((r i * Real.log (r i) : ℝ) : ℂ)) * star U).trace.re = _
    rw [trace_unitary hU]
    simp [Matrix.trace_diagonal, Complex.re_sum]
  have hlogσ : (ρ * cfc Real.log σ).trace.re = ∑ ij : n × n, (r ij.1 * Real.log (s ij.2)) * w ij := by
    rw [spectral_cfc hσ.isHermitian]
    change (ρ * (V * diagonal (fun j => (Real.log (s j) : ℂ)) * star V)).trace.re = _
    rw [← trace_rotate, trace_diag_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [diag_in_basis (V := V) hρform, Finset.sum_mul, mul_right_comm]
    rfl
  have hD : (ρ * cfc Real.log ρ - ρ * cfc Real.log σ + σ - ρ).trace.re =
      ∑ ij : n × n, (r ij.1 * (Real.log (r ij.1) - Real.log (s ij.2)) - r ij.1 + s ij.2) * w ij := by
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hlogρ, hlogσ]
    simp only [mul_sub, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_row_weight (fun i => r i * Real.log (r i)) w hrow,
      sum_row_weight r w hrow, sum_col_weight s w hcol, hrtrace, hstrace]
    ring
  obtain ⟨S, hS, hnorm⟩ := traceNorm_sign (hρ.isHermitian.sub hσ.isHermitian)
  let E := star V * S * U
  have hE : E ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem
    ((unitary _).mul_mem (Unitary.star_mem hV) hS) hU
  let e (ij : n × n) := Complex.normSq (E ij.2 ij.1)
  have he : ∑ ij : n × n, ((r ij.1 + 2 * s ij.2) / 3) * e ij ≤ 1 := by
    simp only [add_div, add_mul, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [sum_row_weight r e (col_normSq hE), sum_col_weight s e (row_normSq hE), hrtrace, hstrace]
    linarith
  have hT : traceNorm (ρ - σ) = ∑ ij : n × n, (r ij.1 - s ij.2) * (C ij.1 ij.2 * E ij.2 ij.1).re := by
    rw [hnorm, Fintype.sum_prod_type]
    have h := trace_mixed hU hV r s S
    rwa [← hρform, ← hσform] at h
  rw [hT, hD]
  exact weighted_bound (fun ij : n × n => r ij.1) (fun ij : n × n => s ij.2)
    (fun ij => C ij.1 ij.2) (fun ij => E ij.2 ij.1) (fun ij => hr ij.1) (fun ij => hs ij.2) hsupp he

private theorem traceNorm_eigenvalues (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  have habs : cfc Real.sqrt (Xᴴ * X) = cfc (fun x : ℝ => |x|) X := by
    rw [hX.eq, ← pow_two, ← cfc_pow_id (R := ℝ) X 2 hX.isSelfAdjoint,
      ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X hX.isSelfAdjoint
        Real.continuous_sqrt.continuousOn (by fun_prop)]
    congr 1
    funext x
    exact Real.sqrt_sq_eq_abs x
  rw [traceNorm, habs, spectral_cfc hX, trace_unitary hX.eigenvectorUnitary.property]
  simp [Matrix.trace_diagonal, Complex.re_sum]

end CompressedPinsker

open QAlgorithms (traceNorm)

private theorem finite_pinsker {n : Type} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hXt : X.trace.re ≤ 1) (hYt : Y.trace.re ≤ 1) :
    ENNReal.ofReal (traceNorm (X - Y) ^ 2 / 2) ≤ finiteRelativeEntropy X Y := by
  unfold finiteRelativeEntropy
  split
  · exact ENNReal.ofReal_le_ofReal (CompressedPinsker.pinskerNats X Y hX hY hXt hYt ‹_›)
  · exact le_top

/-- A spectral expansion on a finite block gives a nuclear expansion after zero extension. -/
private theorem traceSize_cut_le {I : Type} (s : Finset I) (X : Matrix I I ℂ)
    (hX : (compress s X).IsHermitian) :
    traceSize (cutMatrix s X) ≤ ENNReal.ofReal (traceNorm (compress s X)) := by
  let U : Matrix s s ℂ := hX.eigenvectorUnitary
  let d : s → ℝ := hX.eigenvalues
  let col (k : s) (i : I) : ℂ := if hi : i ∈ s then U ⟨i, hi⟩ k else 0
  let v (k : s) : Hilbert I := ⟨col k, memℓp_gen (summable_of_ne_finset_zero (s := s)
    (fun i hi => by simp [col, hi]))⟩
  have hv (k : s) : ‖v k‖ = 1 := by
    have hn := (hilbertNormSq (v k)).tsum_eq
    have hsum : (∑' i, ‖v k i‖ ^ 2) = ∑ i ∈ s, ‖v k i‖ ^ 2 :=
      tsum_eq_sum (s := s) (fun i hi => by change ‖col k i‖ ^ 2 = 0; simp [col, hi])
    rw [hsum, ← Finset.sum_coe_sort] at hn
    have hnorm : (∑ i : s, ‖v k i.val‖ ^ 2) = 1 := by
      calc
        _ = ∑ i : s, Complex.normSq (U i k) := by
          apply Finset.sum_congr rfl
          intro i _
          change ‖col k i.val‖ ^ 2 = _
          simp [col, i.property, Complex.sq_norm]
        _ = 1 := CompressedPinsker.col_normSq hX.eigenvectorUnitary.property k
    rw [hnorm] at hn
    nlinarith [norm_nonneg (v k)]
  have hcoef (i j : I) : cutMatrix s X i j = ∑' k : s, ((d k : ℂ) • v k) i * star (v k j) := by
    simp only [tsum_fintype, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change cutMatrix s X i j = ∑ k : s, (d k : ℂ) * col k i * star (col k j)
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · have h := congrArg (fun M : Matrix s s ℂ => M ⟨i, hi⟩ ⟨j, hj⟩) hX.spectral_theorem
      change X i j = (U * diagonal (fun k => (d k : ℂ)) * star U) ⟨i, hi⟩ ⟨j, hj⟩ at h
      rw [Matrix.mul_apply] at h
      simpa [cutMatrix, hi, hj, col, Matrix.mul_diagonal, Matrix.star_apply, mul_comm, mul_left_comm] using h
    all_goals simp [cutMatrix, hi, hj, col]
  refine (traceSize_le_series (fun k => (d k : ℂ) • v k) v (Summable.of_finite) hcoef).2.trans ?_
  rw [CompressedPinsker.traceNorm_eigenvalues _ hX, tsum_fintype]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one]
  exact le_rfl

private theorem state_pinsker {I : Type} (rho sigma : State I) :
    distanceSquared rho sigma / 2 ≤ stateRelativeEntropyNats rho sigma := by
  by_cases htop : stateRelativeEntropyNats rho sigma = ⊤
  · rw [htop]
    exact le_top
  let D := stateRelativeEntropyNats rho sigma
  let c := Real.sqrt (2 * D.toReal)
  have hct : c ^ 2 = 2 * D.toReal := Real.sq_sqrt (by positivity)
  have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
  let X := rho.coefficients
  let Y := sigma.coefficients
  have hb (s : Finset I) : traceSize (cutMatrix s X - cutMatrix s Y) ≤ ENNReal.ofReal c := by
    have hX := compress_psd s rho.density.2.1
    have hY := compress_psd s sigma.density.2.1
    have hXt : (compress s X).trace.re ≤ 1 := (trace_compress s _).trans_le (mass_le_one rho s)
    have hYt : (compress s Y).trace.re ≤ 1 := (trace_compress s _).trans_le (mass_le_one sigma s)
    have hfin := (finite_pinsker _ _ hX hY hXt hYt).trans
      (le_iSup (fun t : Finset I => finiteRelativeEntropy (compress t X) (compress t Y)) s : _ ≤ D)
    have hreal : (traceNorm (compress s X - compress s Y)) ^ 2 / 2 ≤ D.toReal := by
      have h := ENNReal.toReal_mono htop hfin
      change (ENNReal.ofReal (traceNorm (compress s X - compress s Y) ^ 2 / 2)).toReal ≤ D.toReal at h
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hle : traceNorm (compress s X - compress s Y) ≤ c := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < traceNorm (compress s X - compress s Y) + c by linarith)]
    have hm : cutMatrix s X - cutMatrix s Y = cutMatrix s (X - Y) := by
      ext i j
      by_cases h : i ∈ s ∧ j ∈ s <;> simp [cutMatrix, h]
    rw [hm]
    exact (traceSize_cut_le s (X - Y) (hX.isHermitian.sub hY.isHermitian)).trans (ENNReal.ofReal_le_ofReal hle)
  have ht (A : State I) : Tendsto (fun s : Finset I => ENNReal.ofReal (2 * √(1 - mass s A.coefficients)))
      atTop (𝓝 0) := by
    have hmass : Tendsto (mass · A.coefficients) atTop (𝓝 1) := A.density.2.2.2 ▸ A.density.2.2.1.hasSum
    have h := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub hmass).sqrt.const_mul 2)
    simpa using h
  have hfull : traceSize (X - Y) ≤ ENNReal.ofReal c := by
    have hl := ((ht rho).add (tendsto_const_nhds (x := ENNReal.ofReal c))).add (ht sigma)
    simp only [zero_add, add_zero] at hl
    refine ge_of_tendsto' hl fun s => ?_
    have h1 := (traceSize_sub_cut (density_psd rho.density) rho.density.2.2.1 rho.density.2.2.2 s).1
    have h2 := (traceSize_sub_cut (density_psd sigma.density) sigma.density.2.2.1 sigma.density.2.2.2 s).2
    let L := X - cutMatrix s X
    let M := cutMatrix s X - cutMatrix s Y
    let R := cutMatrix s Y - Y
    have hL : L + M + R = X - Y := by dsimp [L, M, R]; abel
    have hLM := traceSize_add L M
    have hLMR := traceSize_add (L + M) R
    have hs : traceSize (L + M + R) ≤ traceSize L + traceSize M + traceSize R :=
      hLMR.trans (add_le_add_left hLM (traceSize R))
    rw [← hL]
    exact hs.trans (add_le_add (add_le_add h1 (hb s)) h2)
  change traceSize (X - Y) ^ 2 / 2 ≤ D
  calc
    _ ≤ (ENNReal.ofReal c) ^ 2 / 2 := ENNReal.div_le_div_right (pow_le_pow_left' hfull 2) _
    _ = D := by
      rw [← ENNReal.ofReal_pow hc₀, ← (ENNReal.ofReal_ofNat 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), hct,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal htop]

/-! ### Corollary 4 -/

private theorem Ensemble.capacity_bound {I : Type} [Countable I] {A : Set (State I)}
    (e : Ensemble A) (omega : State I) (h : RadiusCenter A omega) :
    e.info + stateRelativeEntropyNats e.average omega ≤ setChiCapacity A := by
  calc
    e.info + stateRelativeEntropyNats e.average omega
      ≤ ∑ i, (e.weight i : ℝ≥0∞) * stateRelativeEntropyNats (e.signal i) omega := e.donald omega
    _ ≤ ∑ i, (e.weight i : ℝ≥0∞) * setChiCapacity A :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right (h _ (e.valid i)) _
    _ = setChiCapacity A := by
      rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, e.normalized, ENNReal.coe_one, one_mul]

end CapacityDeficit

open CapacityDeficit

/-- Corollary 4 of Shirokov, arXiv:quant-ph/0510073v2. -/
theorem solution {I : Type} [Countable I] [Nonempty I]
    (A : Set (State I)) (hA : A.Nonempty) (hfinite : setChiCapacity A < ⊤)
    (mu : GeneralizedEnsemble I) (hmu : FiniteEnsembleOn mu A) :
    measureHolevo (mu : Measure (State I)) < ⊤ ∧
      stateRelativeEntropyNats (probabilityAverage mu) (optimalAverage A hA) < ⊤ ∧
      stateRelativeEntropyNats (probabilityAverage mu) (optimalAverage A hA) ≤
        ENNReal.ofReal ((setChiCapacity A).toReal - (measureHolevo (mu : Measure (State I))).toReal) ∧
      distanceSquared (probabilityAverage mu) (optimalAverage A hA) / 2 ≤
        stateRelativeEntropyNats (probabilityAverage mu) (optimalAverage A hA) := by
  have hcenter : RadiusCenter A (optimalAverage A hA) := by
    have h := center_exists A hA hfinite
    rw [optimalAverage, dif_pos h]
    exact Classical.choose_spec h
  obtain ⟨e, he⟩ := ensemble_of_measure mu hmu
  have havg : probabilityAverage mu = e.average := state_ext <| by
    rw [probabilityAverage_coefficients, ← he, e.mean_eq]
    rfl
  have hsum := e.capacity_bound _ hcenter
  have hinfo : e.info < ⊤ := ((le_self_add : e.info ≤ e.info + _).trans hsum).trans_lt hfinite
  have hD : stateRelativeEntropyNats e.average (optimalAverage A hA) < ⊤ :=
    ((le_add_self : stateRelativeEntropyNats e.average (optimalAverage A hA) ≤ e.info + _).trans hsum).trans_lt hfinite
  rw [havg, ← he, e.info_eq]
  refine ⟨hinfo, hD, ?_, state_pinsker _ _⟩
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite.ne,
    ENNReal.ofReal_toReal hinfo.ne]
  exact ENNReal.le_sub_of_add_le_left hinfo.ne (by simpa only [add_comm] using hsum)

end
