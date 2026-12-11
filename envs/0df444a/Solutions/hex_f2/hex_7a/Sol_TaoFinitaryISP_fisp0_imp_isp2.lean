-- Prove2me | solution 1 for TaoFinitaryISP.fisp0_imp_isp2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T14:06:53.567206+00:00
-- url     : https://prove2.me/submissions/36c25b96-a323-4226-a89d-414d0198dec3

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Theorems.hex_ba.hex_76.Thm_TaoFinitaryISP_lemma4_ii

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-!
# Blueprint: Tao (2010), Conjecture 7, ISP2 ⇔ FISP0, both directions

Every `sorry` below is a stub proved in a `Part<X>.lean` file; the two directions and the
equivalence at the end are proved from the stubs here.
-/
/-! ## Finite coordinate spaces inside `ℓ²` -/
/-- Zero extension `ℓ²(K) → ℓ²(ℕ)`: `v ↦ Σ_{i<K} v_i e_i`. -/
noncomputable def ext (K : ℕ) : Fin2 K →L[ℂ] L2 :=
  ∑ i : Fin K, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 (i : ℕ)).comp
    (EuclideanSpace.proj i)

/-- Truncation `ℓ²(ℕ) → ℓ²(K)`: `x ↦ (x_0, …, x_{K-1})`. -/
noncomputable def trunc (K : ℕ) : L2 →L[ℂ] Fin2 K :=
  (EuclideanSpace.equiv (Fin K) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin K => lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (i : ℕ))

/-- The compression `P_K T P_K` of an operator on `ℓ²(ℕ)`, as an operator on `ℓ²(K)`. -/
noncomputable def compress (K : ℕ) (T : L2 →L[ℂ] L2) : Fin2 K →L[ℂ] Fin2 K :=
  (trunc K).comp (T.comp (ext K))

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem ext_eq_sum (K : ℕ) (v : Fin2 K) :
    ext K v = ∑ i : Fin K, lp.single 2 (i : ℕ) (v i) := by
  simp [ext]

theorem ext_apply (K : ℕ) (v : Fin2 K) (i : ℕ) : ext K v i = finSeq v i := by
  rw [ext_eq_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, finSeq]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      rw [Pi.single_apply, if_neg]
      intro e; exact hb (Fin.ext e.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [Pi.single_apply, if_neg]
    intro e; exact h (e ▸ b.2)

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part A: basic facts -/
alias ext_apply := TaoFinitaryISP.FISP.PartA.ext_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem trunc_apply (K : ℕ) (x : L2) (i : Fin K) : trunc K x i = x i := by
  simp [trunc]
  rfl

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias trunc_apply := TaoFinitaryISP.FISP.PartA.trunc_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem inner_ext_ext (K : ℕ) (v w : Fin2 K) : ⟪ext K v, ext K w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range K)]
  · rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range (fun i => ⟪ext K v i, ext K w i⟫_ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ext_apply, ext_apply, finSeq, finSeq, dif_pos i.2, dif_pos i.2]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [ext_apply, finSeq, dif_neg (by omega), inner_zero_left]

theorem norm_ext (K : ℕ) (v : Fin2 K) : ‖ext K v‖ = ‖v‖ := by
  have h := inner_ext_ext K v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ext K v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias norm_ext := TaoFinitaryISP.FISP.PartA.norm_ext

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem norm_trunc_le (K : ℕ) (x : L2) : ‖trunc K x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp x
  have hs := (lp.memℓp x).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hs
  have h2 : ‖trunc K x‖ ^ 2 = ∑ i : Fin K, ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [trunc_apply]
  have h3 : ‖trunc K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h2, h1, Fin.sum_univ_eq_sum_range (fun i => ‖x i‖ ^ 2)]
    exact hs.sum_le_tsum _ (fun i _ => by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias norm_trunc_le := TaoFinitaryISP.FISP.PartA.norm_trunc_le

alias inner_ext_ext := TaoFinitaryISP.FISP.PartA.inner_ext_ext

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem ext_trunc_apply (K : ℕ) (x : L2) (i : ℕ) :
    ext K (trunc K x) i = if i < K then x i else 0 := by
  rw [ext_apply, finSeq]
  split_ifs with h
  · rw [trunc_apply]
  · rfl

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

alias ext_trunc_apply := TaoFinitaryISP.FISP.PartA.ext_trunc_apply

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- `coeff T i j` is the `i`-th coordinate of `T e_j`. -/
theorem coeff_eq (T : L2 →L[ℂ] L2) (i j : ℕ) : coeff T i j = T (lp.single 2 j (1 : ℂ)) i := by
  unfold coeff
  rw [lp.inner_single_left]
  simp

/-- `finCoeff` in coordinates. -/
theorem finCoeff_eq {n : ℕ} (T : Fin2 n →L[ℂ] Fin2 n) (i j : ℕ) :
    finCoeff T i j = if h : i < n ∧ j < n then
      T (EuclideanSpace.single (⟨j, h.2⟩ : Fin n) (1 : ℂ)) ⟨i, h.1⟩ else 0 := by
  unfold finCoeff
  split_ifs with h
  · rw [EuclideanSpace.inner_single_left]; simp
  · rfl

theorem ext_single (K : ℕ) (j : Fin K) :
    ext K (EuclideanSpace.single j (1 : ℂ)) = lp.single 2 (j : ℕ) (1 : ℂ) := by
  ext i
  rw [ext_apply, lp.single_apply]
  unfold finSeq
  split_ifs with h
  · rw [PiLp.single_apply]
    by_cases hij : i = (j : ℕ)
    · subst hij; simp
    · rw [Pi.single_eq_of_ne hij, if_neg]; intro h'; exact hij (congrArg Fin.val h')
  · rw [Pi.single_eq_of_ne]; intro h'; exact h (h' ▸ j.2)

theorem nnnorm_finCoeff_compress_le (K : ℕ) (T : L2 →L[ℂ] L2) (i j : ℕ) :
    ‖finCoeff (compress K T) i j‖₊ ≤ ‖coeff T i j‖₊ := by
  rw [finCoeff_eq, coeff_eq]
  split_ifs with h
  · apply le_of_eq
    simp only [compress, ContinuousLinearMap.comp_apply, trunc_apply, ext_single]
  · simp

theorem norm_compress_le (K : ℕ) (T : L2 →L[ℂ] L2) : ‖compress K T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  calc ‖compress K T v‖ = ‖trunc K (T (ext K v))‖ := rfl
    _ ≤ ‖T (ext K v)‖ := norm_trunc_le _ _
    _ ≤ ‖T‖ * ‖ext K v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [norm_ext]

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part B: operators, coefficients, tightness transfer -/
alias norm_compress_le := TaoFinitaryISP.FISP.PartB.norm_compress_le

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem isFTight_mono {F G : ℕ → ℕ} (hFG : ∀ k, F k ≤ G k) {a : ℕ → ℕ → ℂ}
    (h : IsFTight F a) : IsFTight G a := by
  intro N hN
  obtain ⟨h1, h2⟩ := h N hN
  refine ⟨fun i hi => le_trans (ENNReal.tsum_le_tsum fun j => ?_) (h1 i hi),
    fun j hj => le_trans (ENNReal.tsum_le_tsum fun i => ?_) (h2 j hj)⟩
  · by_cases h3 : G N ≤ j + 1
    · rw [if_pos h3, if_pos ((hFG N).trans h3)]
    · rw [if_neg h3]; exact bot_le
  · by_cases h3 : G N ≤ i + 1
    · rw [if_pos h3, if_pos ((hFG N).trans h3)]
    · rw [if_neg h3]; exact bot_le

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias isFTight_mono := TaoFinitaryISP.FISP.PartB.isFTight_mono

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem isFTight_compress {F : ℕ → ℕ} (K : ℕ) {T : L2 →L[ℂ] L2} (h : IsFTight F (coeff T)) :
    IsFTight F (finCoeff (compress K T)) := by
  intro N hN
  obtain ⟨h1, h2⟩ := h N hN
  refine ⟨fun i hi => le_trans (ENNReal.tsum_le_tsum fun j => ?_) (h1 i hi),
    fun j hj => le_trans (ENNReal.tsum_le_tsum fun i => ?_) (h2 j hj)⟩
  · split_ifs
    · gcongr; exact_mod_cast nnnorm_finCoeff_compress_le K T i j
    · exact le_rfl
  · split_ifs
    · gcongr; exact_mod_cast nnnorm_finCoeff_compress_le K T i j
    · exact le_rfl

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias isFTight_compress := TaoFinitaryISP.FISP.PartB.isFTight_compress

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem isTupleTight_mono {F G : ℕ → ℕ} (hFG : ∀ k, F k ≤ G k) {l : List ℕ} {x : ℕ → ℂ}
    (h : IsTupleTight G l x) : IsTupleTight F l x := by
  intro k hk
  refine (h k hk).trans ?_
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hFG _)

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias isTupleTight_mono := TaoFinitaryISP.FISP.PartB.isTupleTight_mono

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- A tuple-tight sequence is tight for every prefix of the tuple. -/
theorem isTupleTight_take {F : ℕ → ℕ} {l : List ℕ} {x : ℕ → ℂ} (h : IsTupleTight F l x)
    (m : ℕ) : IsTupleTight F (l.take m) x := by
  intro k hk
  have hk' : k < l.length := by rw [List.length_take] at hk; omega
  have e1 : (l.take m)[k] = l[k] := List.getElem_take
  have e2 : (0 :: l.take m)[k]'(Nat.lt_succ_of_lt hk) = (0 :: l)[k]'(Nat.lt_succ_of_lt hk') := by
    cases k with
    | zero => rfl
    | succ k => simp
  rw [e1, e2]
  exact h k hk'

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias isTupleTight_take := TaoFinitaryISP.FISP.PartB.isTupleTight_take

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartB
open TaoFinitaryISP TaoFinitaryISP.FISP

end TaoFinitaryISP.FISP.PartB
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP

/-! ## Direction FISP0 ⇒ ISP2 -/
/-- A tuple is good for `T` when tuple-tight unit vectors `v, w` have `|⟨Tⁿ v, w⟩| ≤ 2/m`,
`n ≤ m`, `m` its length. -/
def Good (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (l : List ℕ) : Prop :=
  ∃ v w : L2, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ IsTupleTight F l (fun i => v i) ∧
    IsTupleTight F l (fun i => w i) ∧
    ∀ n ≤ l.length, ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 2 / (l.length : ℝ)

/-- Tao's `𝒯'`. -/
def Bad (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (l : List ℕ) : Prop :=
  IsIncTuple l ∧ 2 ≤ l.length ∧ ¬ Good F T l

/-- Tao's `𝒯`: the elements of `𝒯'` with no proper initial segment in `𝒯'`. -/
def MinBad (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) : Set (List ℕ) :=
  {l | Bad F T l ∧ ∀ m < l.length, ¬ Bad F T (l.take m)}

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartCD
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem ofFn_take (N : ℕ → ℕ) (m k : ℕ) :
    (List.ofFn fun i : Fin m => N i).take k = List.ofFn fun i : Fin (min k m) => N i := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem tight_prefix {F : ℕ → ℕ} {N : ℕ → ℕ} {x : ℕ → ℂ} {m j : ℕ}
    (h : IsTupleTight F (List.ofFn fun i : Fin m => N i) x) (hj : j ≤ m) :
    IsTupleTight F (List.ofFn fun i : Fin j => N i) x := by
  have := isTupleTight_take h j
  rwa [ofFn_take, Nat.min_eq_left hj] at this

theorem isIncTuple_ofFn (N : ℕ → ℕ) (hN : IsIncSeq N) (m : ℕ) (hm : 1 ≤ m) :
    IsIncTuple (List.ofFn fun i : Fin m => N i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact hN.1 hij
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact lt_of_lt_of_le hN.2 (hN.1.monotone (Nat.zero_le _))

/-- If `MinBad` is not a barrier, some increasing sequence has no initial segment in it. -/
theorem exists_seq_of_not_barrier (F : ℕ → ℕ) (T : L2 →L[ℂ] L2)
    (h : ¬ IsBarrier (MinBad F T)) :
    ∃ N : ℕ → ℕ, IsIncSeq N ∧ ∀ m, (List.ofFn fun i : Fin m => N i) ∉ MinBad F T := by
  by_contra hc
  push Not at hc
  apply h
  refine ⟨fun l hl => hl.1.1, hc, ?_⟩
  intro l hl m' hm' hmem
  exact hl.2 m' hm' hmem.1

end TaoFinitaryISP.FISP.PartCD
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part C: the barrier dichotomy -/
alias exists_seq_of_not_barrier := TaoFinitaryISP.FISP.PartCD.exists_seq_of_not_barrier

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartCD
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- A sequence with no initial segment in `MinBad` has every initial segment of length `≥ 2` good. -/
theorem good_of_not_minBad (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (N : ℕ → ℕ) (hN : IsIncSeq N)
    (h : ∀ m, (List.ofFn fun i : Fin m => N i) ∉ MinBad F T) (m : ℕ) (hm : 2 ≤ m) :
    Good F T (List.ofFn fun i : Fin m => N i) := by
  by_contra hg
  have hex : ∃ m, Bad F T (List.ofFn fun i : Fin m => N i) :=
    ⟨m, isIncTuple_ofFn N hN m (by omega), by simpa using hm, hg⟩
  classical
  apply h (Nat.find hex)
  refine ⟨Nat.find_spec hex, ?_⟩
  intro k hk hbad
  simp only [List.length_ofFn] at hk
  rw [ofFn_take, Nat.min_eq_left hk.le] at hbad
  exact Nat.find_min hex hk hbad

end TaoFinitaryISP.FISP.PartCD
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias good_of_not_minBad := TaoFinitaryISP.FISP.PartCD.good_of_not_minBad

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartCD
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem caseA (F : ℕ → ℕ) (hF : IsGrowthFunction F) (T : L2 →L[ℂ] L2) (N : ℕ → ℕ)
    (hN : IsIncSeq N) (hgood : ∀ m, 2 ≤ m → Good F T (List.ofFn fun i : Fin m => N i)) :
    ∃ v w : L2, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      IsSeqTight F N (fun i => v i) ∧ IsSeqTight F N (fun i => w i) ∧
      ∀ n : ℕ, ⟪(T ^ n) v, w⟫_ℂ = 0 := by
  choose vs ws hv hw hvt hwt hin using fun k => hgood (k + 2) (by omega)
  simp only [List.length_ofFn] at hin
  obtain ⟨φ, hφ, v, hv1, hvT, hvlim⟩ := lemma4_ii F hF N hN vs
    (fun k => ⟨hv k, tight_prefix (hvt k) (by omega)⟩)
  have hφk : ∀ k, k ≤ φ k := fun k => hφ.le_apply
  obtain ⟨ψ, hψ, w, hw1, hwT, hwlim⟩ := lemma4_ii F hF N hN (fun k => ws (φ k))
    (fun k => ⟨hw (φ k), tight_prefix (hwt (φ k)) (by have := hφk k; omega)⟩)
  have hψk : ∀ k, k ≤ ψ k := fun k => hψ.le_apply
  refine ⟨v, w, hv1, hw1, hvT, hwT, fun n => ?_⟩
  have hvlim' : Tendsto (fun k => vs (φ (ψ k))) atTop (𝓝 v) :=
    hvlim.comp hψ.tendsto_atTop
  have hlim : Tendsto (fun k => ⟪(T ^ n) (vs (φ (ψ k))), ws (φ (ψ k))⟫_ℂ) atTop
      (𝓝 ⟪(T ^ n) v, w⟫_ℂ) :=
    (((T ^ n).continuous.tendsto v).comp hvlim').inner hwlim
  have hnorm := hlim.norm
  have hzero : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop 2
  have hle : ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hnorm hzero ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have hk1 : k ≤ φ (ψ k) := le_trans (hψk k) (hφk _)
    have h1 := hin (φ (ψ k)) n (by omega)
    refine h1.trans ?_
    have hk2 : ((k : ℝ) + 2) ≤ ((φ (ψ k) + 2 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : k + 2 ≤ φ (ψ k) + 2)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hk2
  exact norm_le_zero_iff.mp hle

end TaoFinitaryISP.FISP.PartCD
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part D: case A (not a barrier), by Lemma 4 (ii) -/
alias caseA := TaoFinitaryISP.FISP.PartCD.caseA

/-! ### The faster growth function -/
/-- The support bound after `a` steps of `b ↦ F(b · 16a⁴)` from `a` (each step: `R = 4a²`, `B = A·R²`). -/
def spread (F : ℕ → ℕ) (a : ℕ) : ℕ := (fun b => F (b * (16 * a ^ 4)))^[a] a

/-- What `F'` must dominate at `k`. -/
def bound (F : ℕ → ℕ) (k : ℕ) : ℕ := spread F k + 16 * (k + 1) ^ 2 + F k

/-- The faster growth function `F'`. -/
def Fpr (F : ℕ → ℕ) (k : ℕ) : ℕ := k + ∑ i ∈ Finset.range (k + 1), bound F i

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem bound_le_Fpr (F : ℕ → ℕ) (k : ℕ) : bound F k ≤ Fpr F k := by
  unfold Fpr
  have := Finset.single_le_sum (f := bound F) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)
  omega

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
alias bound_le_Fpr := TaoFinitaryISP.FISP.PartA.bound_le_Fpr

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartA
open TaoFinitaryISP TaoFinitaryISP.FISP
theorem le_Fpr (F : ℕ → ℕ) (k : ℕ) : F k ≤ Fpr F k := by
  have := bound_le_Fpr F k
  unfold bound at this
  omega

theorem Fpr_growth (F : ℕ → ℕ) : IsGrowthFunction (Fpr F) := by
  unfold IsGrowthFunction
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold Fpr
  rw [Finset.sum_range_succ _ (k + 1)]
  omega

end TaoFinitaryISP.FISP.PartA
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part E: `Fpr` -/
alias Fpr_growth := TaoFinitaryISP.FISP.PartA.Fpr_growth

alias le_Fpr := TaoFinitaryISP.FISP.PartA.le_Fpr

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartF
open TaoFinitaryISP TaoFinitaryISP.FISP
/-! ## Coordinate projections -/
/-- The coordinate projection of `ℓ²(ℕ)` onto the indices `< A`. -/
noncomputable def P (A : ℕ) : L2 →L[ℂ] L2 := (ext A).comp (trunc A)

lemma P_apply (A : ℕ) (x : L2) (i : ℕ) : P A x i = if i < A then x i else 0 := by
  simp only [P, ContinuousLinearMap.comp_apply]
  exact ext_trunc_apply A x i

lemma norm_P_le (A : ℕ) (x : L2) : ‖P A x‖ ≤ ‖x‖ := by
  simp only [P, ContinuousLinearMap.comp_apply, norm_ext]
  exact norm_trunc_le A x

lemma P_ext_of_le {A K : ℕ} (h : A ≤ K) (w : Fin2 A) : P K (ext A w) = ext A w := by
  apply lp.ext
  funext i
  rw [P_apply]
  split_ifs with hi
  · rfl
  · rw [ext_apply]
    simp [finSeq, show ¬ i < A by omega]

/-- The squared distance to the projection is bounded by the tail (in Tao's indexing). -/
lemma ofReal_norm_sub_P_sq_le (u : L2) (M : ℕ) :
    ENNReal.ofReal (‖u - P M u‖ ^ 2) ≤ tailSq (fun i => u i) M := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (u - P M u)
  have hsum := (lp.memℓp (u - P M u)).summable hp
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, Real.rpow_natCast] at h1 hsum
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  unfold tailSq
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, P_apply]
  split_ifs with h3 h4 h4
  · simp
  · simp
  · rw [sub_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  · omega

/-! ## The column step -/
lemma coeff_eq (T : L2 →L[ℂ] L2) (i j : ℕ) : coeff T i j = T (lp.single 2 j (1 : ℂ)) i := by
  simp [coeff, lp.inner_single_left]

lemma col_single {F : ℕ → ℕ} {T : L2 →L[ℂ] L2} (hT : IsFTight F (coeff T)) {B j : ℕ}
    (hB : 1 ≤ B) (hj : j < B) :
    ‖T (lp.single 2 j (1 : ℂ)) - P (F B) (T (lp.single 2 j (1 : ℂ)))‖ ^ 2 ≤ 1 / (B : ℝ) := by
  have h1 := ofReal_norm_sub_P_sq_le (T (lp.single 2 j (1 : ℂ))) (F B)
  have h2 := (hT B hB).2 j hj
  simp only [coeff_eq] at h2
  have h3 : ENNReal.ofReal (‖T (lp.single 2 j (1 : ℂ)) - P (F B) (T (lp.single 2 j (1 : ℂ)))‖ ^ 2)
      ≤ ENNReal.ofReal (1 / (B : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hB), ENNReal.ofReal_natCast]
    exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

lemma ext_eq_sum (A : ℕ) (w : Fin2 A) :
    ext A w = ∑ j : Fin A, w j • lp.single 2 (j : ℕ) (1 : ℂ) := by
  simp [ext, ← lp.single_smul]

/-- Column step: the part of `T y` beyond `F B` is small when `y` lives below `A ≤ B`. -/
lemma col_step {F : ℕ → ℕ} {T : L2 →L[ℂ] L2} (hT : IsFTight F (coeff T)) {A B : ℕ}
    (hAB : A ≤ B) (hB : 1 ≤ B) (w : Fin2 A) :
    ‖T (ext A w) - P (F B) (T (ext A w))‖ ^ 2 * B ≤ A * ‖w‖ ^ 2 := by
  set D : L2 →L[ℂ] L2 := T - (P (F B)).comp T with hDdef
  have hD : ∀ y, T y - P (F B) (T y) = D y := fun y => by simp [D]
  have he : ∀ j : Fin A, ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖ ^ 2 ≤ 1 / (B : ℝ) := fun j => by
    rw [← hD]; exact col_single hT hB (by omega)
  rw [hD, ext_eq_sum, map_sum]
  simp only [map_smul]
  have hcs : ‖∑ j : Fin A, w j • D (lp.single 2 (j : ℕ) (1 : ℂ))‖ ≤
      ∑ j : Fin A, ‖w j‖ * ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [norm_smul]))
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin A => ‖w j‖)
    (fun j => ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖)
  have hsumD : ∑ j : Fin A, ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖ ^ 2 ≤ A * (1 / (B : ℝ)) := by
    calc _ ≤ ∑ _j : Fin A, (1 / (B : ℝ)) := Finset.sum_le_sum fun j _ => he j
      _ = _ := by simp
  have hw : ∑ j, ‖w j‖ ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  calc ‖∑ j : Fin A, w j • D (lp.single 2 (j : ℕ) (1 : ℂ))‖ ^ 2 * B
      ≤ (∑ j : Fin A, ‖w j‖ * ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖) ^ 2 * B := by gcongr
    _ ≤ (∑ j, ‖w j‖ ^ 2) * (∑ j : Fin A, ‖D (lp.single 2 (j : ℕ) (1 : ℂ))‖ ^ 2) * B := by
        gcongr
    _ ≤ ‖w‖ ^ 2 * (A * (1 / (B : ℝ))) * B := by rw [hw]; gcongr
    _ = A * ‖w‖ ^ 2 := by field_simp

/-! ## The tracking induction -/
/-- If `z_{t+1} = Q (T z_t)` with `Q`, `T` contractions, and `y` moves by at most `δ` under
`T` per step (and is fixed by `Q`), then `z_n` stays within `‖z_0 - y_0‖ + n δ` of `y_n`. -/
lemma track (T Q : L2 →L[ℂ] L2) (hT1 : ‖T‖ ≤ 1) (hQ : ∀ u, ‖Q u‖ ≤ ‖u‖) (y z : ℕ → L2) (δ : ℝ)
    (hz : ∀ t, z (t + 1) = Q (T (z t))) (n : ℕ)
    (hstep : ∀ t < n, ‖T (y t) - y (t + 1)‖ ≤ δ) (hQy : ∀ t < n, Q (y (t + 1)) = y (t + 1)) :
    ‖z n - y n‖ ≤ ‖z 0 - y 0‖ + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => hstep t (by omega)) (fun t ht => hQy t (by omega))
    have e1 : T (z n) - y (n + 1) = T (z n - y n) + (T (y n) - y (n + 1)) := by
      rw [map_sub]; abel
    have e : z (n + 1) - y (n + 1) = Q (T (z n - y n) + (T (y n) - y (n + 1))) := by
      rw [hz, ← e1, map_sub, hQy n (by omega)]
    have hTn : ‖T (z n - y n)‖ ≤ ‖z n - y n‖ :=
      (T.le_opNorm _).trans (by nlinarith [norm_nonneg (z n - y n)])
    rw [e]
    calc _ ≤ ‖T (z n - y n) + (T (y n) - y (n + 1))‖ := hQ _
      _ ≤ ‖T (z n - y n)‖ + ‖T (y n) - y (n + 1)‖ := norm_add_le _ _
      _ ≤ ‖z n - y n‖ + δ := add_le_add hTn (hstep n (by omega))
      _ ≤ _ := by push_cast; linarith

/-! ## The supports `A_t` and the vectors `y_t` -/
/-- `A_0 = a`, `A_{t+1} = F (A_t · 16 a⁴)`. -/
def Aseq (F : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 => F (Aseq F a t * (16 * a ^ 4))

lemma Aseq_eq_iterate (F : ℕ → ℕ) (a t : ℕ) :
    Aseq F a t = (fun b => F (b * (16 * a ^ 4)))^[t] a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

lemma Aseq_mono {F : ℕ → ℕ} (hF : IsGrowthFunction F) {a : ℕ} (ha : 1 ≤ a) :
    Monotone (Aseq F a) := by
  refine monotone_nat_of_le_succ fun t => ?_
  show Aseq F a t ≤ F (Aseq F a t * (16 * a ^ 4))
  calc Aseq F a t ≤ Aseq F a t * (16 * a ^ 4) := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := StrictMono.le_apply hF

/-- `y_0 = P_a x`, `y_{t+1} = P_{A_{t+1}} (T y_t)`. -/
noncomputable def yseq (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (a : ℕ) (x : L2) : ℕ → L2
  | 0 => P a x
  | t + 1 => P (Aseq F a (t + 1)) (T (yseq F T a x t))

lemma yseq_norm_le (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (hT1 : ‖T‖ ≤ 1) (a : ℕ) (x : L2) (t : ℕ) :
    ‖yseq F T a x t‖ ≤ ‖x‖ := by
  induction t with
  | zero => exact norm_P_le _ _
  | succ t ih =>
    refine (norm_P_le _ _).trans ((T.le_opNorm _).trans ?_)
    nlinarith [norm_nonneg (yseq F T a x t)]

lemma yseq_ext (F : ℕ → ℕ) (T : L2 →L[ℂ] L2) (a : ℕ) (x : L2) (t : ℕ) :
    ∃ w : Fin2 (Aseq F a t), yseq F T a x t = ext (Aseq F a t) w := by
  cases t with
  | zero => exact ⟨_, rfl⟩
  | succ t => exact ⟨_, rfl⟩

/-- One step of the `y` recursion moves by at most `1 / (4 a²)`. -/
lemma yseq_step {F : ℕ → ℕ} (hF : IsGrowthFunction F) {T : L2 →L[ℂ] L2} (hT1 : ‖T‖ ≤ 1)
    (hT : IsFTight F (coeff T)) {a : ℕ} (ha : 1 ≤ a) {x : L2} (hx : ‖x‖ ≤ 1) (t : ℕ) :
    ‖T (yseq F T a x t) - yseq F T a x (t + 1)‖ ≤ 1 / (4 * (a : ℝ) ^ 2) := by
  obtain ⟨w, hw⟩ := yseq_ext F T a x t
  have hA1 : 1 ≤ Aseq F a t := (Aseq_mono hF ha (Nat.zero_le t)).trans' ha
  have hAB : Aseq F a t ≤ Aseq F a t * (16 * a ^ 4) := Nat.le_mul_of_pos_right _ (by positivity)
  have hB1 : 1 ≤ Aseq F a t * (16 * a ^ 4) := hA1.trans hAB
  have hnext : yseq F T a x (t + 1) = P (F (Aseq F a t * (16 * a ^ 4))) (T (yseq F T a x t)) :=
    rfl
  have hcol := col_step hT hAB hB1 w
  rw [← hw, ← hnext] at hcol
  have hwn : ‖w‖ ≤ 1 := by
    rw [← norm_ext, ← hw]; exact (yseq_norm_le F T hT1 a x t).trans hx
  set d := ‖T (yseq F T a x t) - yseq F T a x (t + 1)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hApos : (0 : ℝ) < (Aseq F a t : ℝ) := by exact_mod_cast hA1
  have hBr : ((Aseq F a t * (16 * a ^ 4) : ℕ) : ℝ) = (Aseq F a t : ℝ) * (4 * (a : ℝ) ^ 2) ^ 2 := by
    push_cast; ring
  have ha0 : (0 : ℝ) < 4 * (a : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h1 : (d * (4 * (a : ℝ) ^ 2)) ^ 2 ≤ 1 ^ 2 := by
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [hBr] at hcol
    have : (Aseq F a t : ℝ) * ((d * (4 * (a : ℝ) ^ 2)) ^ 2) ≤ (Aseq F a t : ℝ) * 1 := by nlinarith
    nlinarith
  have h2 : d * (4 * (a : ℝ) ^ 2) ≤ 1 :=
    (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h1
  rw [le_div_iff₀ ha0]
  exact h2

/-! ## Combinatorics of the tuple and the final arithmetic -/
lemma le_getElem_of_isIncTuple {l : List ℕ} (hl : IsIncTuple l) :
    ∀ i (h : i < l.length), i + 1 ≤ l[i] := by
  intro i
  induction i with
  | zero => intro h; exact hl.2.2 _ (List.getElem_mem h)
  | succ i ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := List.pairwise_iff_getElem.1 hl.2.1 i (i + 1) (by omega) h (by omega)
    omega

lemma final_arith (m a n : ℝ) (hm : 0 < m) (hnm : n ≤ m) (hma : m ≤ a) :
    2 * (1 / (4 * m) + n * (1 / (4 * a ^ 2))) ≤ 1 / m := by
  have ha : 0 < a := hm.trans_le hma
  have h1 : n * (1 / (4 * a ^ 2)) ≤ 1 / (4 * m) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hma hma hm.le ha.le, mul_le_mul_of_nonneg_right hnm hm.le]
  have h2 : 2 * (1 / (4 * m) + 1 / (4 * m)) = 1 / m := by field_simp; ring
  linarith

/-- Step 1: tightness at the last index puts `x` within `1/(4m)` of `P_a x`. -/
lemma tail_bound {F' : ℕ → ℕ} (hF' : ∀ k, 16 * (k + 1) ^ 2 ≤ F' k) {l : List ℕ}
    (hl : IsIncTuple l) (k : ℕ) (hlen : l.length = k + 2) {K : ℕ} (v : Fin2 K)
    (hvt : IsTupleTight F' l (finSeq v)) :
    ‖ext K v - P l[k + 1] (ext K v)‖ ≤ 1 / (4 * ((k : ℝ) + 2)) := by
  have hlk := le_getElem_of_isIncTuple hl k (by omega)
  have ht := hvt (k + 1) (by omega)
  simp only [List.getElem_cons_succ] at ht
  have hseq : (fun i => (ext K v) i) = finSeq v := funext (ext_apply K v)
  have h1 := ofReal_norm_sub_P_sq_le (ext K v) l[k + 1]
  rw [hseq] at h1
  have h3 : ((F' l[k] : ℕ) : ℝ≥0∞)⁻¹ ≤ ((16 * (k + 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    apply ENNReal.inv_le_inv.2
    exact_mod_cast (show 16 * (k + 2) ^ 2 ≤ F' l[k] from
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (hF' l[k]))
  have h4 : ((16 * (k + 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (16 * ((k : ℝ) + 2) ^ 2)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast; ring_nf
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans (ht.trans (h3.trans h4.le)))
  have h6 : ‖ext K v - P l[k + 1] (ext K v)‖ ^ 2 ≤ (1 / (4 * ((k : ℝ) + 2))) ^ 2 := by
    convert h5 using 1; field_simp; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6

/-! ## The target -/
theorem localisation (F F' : ℕ → ℕ) (hF : IsGrowthFunction F) (T : L2 →L[ℂ] L2) (hT1 : ‖T‖ ≤ 1)
    (hT : IsFTight F (coeff T)) (hF' : ∀ k, 16 * (k + 1) ^ 2 ≤ F' k) (l : List ℕ)
    (hl : IsIncTuple l) (hm : 2 ≤ l.length) (K : ℕ) (hK : spread F (l.getLast?.getD 0) ≤ K)
    (v : Fin2 K) (hv : ‖v‖ = 1) (hvt : IsTupleTight F' l (finSeq v)) (n : ℕ) (hn : n ≤ l.length) :
    ‖ext K ((compress K T ^ n) v) - (T ^ n) (ext K v)‖ ≤ 1 / (l.length : ℝ) := by
  obtain ⟨k, hlen⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  have hlast : l.getLast?.getD 0 = l[k + 1] := by
    simp [List.getLast?_eq_getElem?, hlen]
  rw [hlast] at hK
  set a := l[k + 1] with ha_def
  have hma : k + 2 ≤ a := le_getElem_of_isIncTuple hl (k + 1) (by omega)
  have ha1 : 1 ≤ a := by omega
  set x := ext K v with hx_def
  have hx : ‖x‖ = 1 := by rw [hx_def, norm_ext, hv]
  have h0 : ‖x - P a x‖ ≤ 1 / (4 * ((k : ℝ) + 2)) := tail_bound hF' hl k hlen v hvt
  have hAK : ∀ t ≤ a, Aseq F a t ≤ K := fun t ht =>
    (Aseq_mono hF ha1 ht).trans (by rw [Aseq_eq_iterate]; exact hK)
  have hstep : ∀ t < n, ‖T (yseq F T a x t) - yseq F T a x (t + 1)‖ ≤ 1 / (4 * (a : ℝ) ^ 2) :=
    fun t _ => yseq_step hF hT1 hT ha1 hx.le t
  -- the true orbit
  have hu := track T (ContinuousLinearMap.id ℂ L2) hT1 (fun u => le_rfl) (yseq F T a x)
    (fun t => (T ^ t) x) (1 / (4 * (a : ℝ) ^ 2))
    (fun t => by rw [pow_succ']; rfl) n hstep (fun _ _ => rfl)
  -- the compressed orbit
  have hz := track T (P K) hT1 (norm_P_le K) (yseq F T a x)
    (fun t => ext K ((compress K T ^ t) v)) (1 / (4 * (a : ℝ) ^ 2))
    (fun t => by rw [pow_succ']; rfl) n hstep
    (fun t ht => by
      obtain ⟨w, hw⟩ := yseq_ext F T a x (t + 1)
      rw [hw]; exact P_ext_of_le (hAK (t + 1) (by omega)) w)
  have e1 : (1 : Fin2 K →L[ℂ] Fin2 K) v = v := rfl
  have e2 : (1 : L2 →L[ℂ] L2) x = x := rfl
  simp only [pow_zero, e1, e2] at hu hz
  have hy0 : yseq F T a x 0 = P a x := rfl
  rw [hy0, ← hx_def] at hz
  rw [hy0] at hu
  have hfin := final_arith ((k : ℝ) + 2) a n (by positivity)
    (by exact_mod_cast (show n ≤ k + 2 by omega)) (by exact_mod_cast hma)
  have hlenR : ((l.length : ℕ) : ℝ) = (k : ℝ) + 2 := by rw [hlen]; push_cast; ring
  rw [hlenR]
  calc ‖ext K ((compress K T ^ n) v) - (T ^ n) x‖
      ≤ ‖ext K ((compress K T ^ n) v) - yseq F T a x n‖ + ‖yseq F T a x n - (T ^ n) x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖x - P a x‖ + n * (1 / (4 * (a : ℝ) ^ 2))) +
        (‖x - P a x‖ + n * (1 / (4 * (a : ℝ) ^ 2))) := by
        rw [norm_sub_rev (yseq F T a x n)]; exact add_le_add hz hu
    _ ≤ 2 * (1 / (4 * ((k : ℝ) + 2)) + n * (1 / (4 * (a : ℝ) ^ 2))) := by linarith
    _ ≤ 1 / ((k : ℝ) + 2) := hfin

end TaoFinitaryISP.FISP.PartF
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part F: the localisation estimate (the step the post leaves unproved) -/
alias localisation := TaoFinitaryISP.FISP.PartF.localisation

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP.PartG
open TaoFinitaryISP TaoFinitaryISP.FISP
/-- Every entry of an increasing tuple is at most its last entry. -/
theorem le_last_of_mem {l : List ℕ} (hl : IsIncTuple l) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.getLast?.getD 0 := by
  have hne : l ≠ [] := hl.1
  rw [List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some]
  have hsplit := List.dropLast_append_getLast hne
  have hp := hl.2.1
  rw [← hsplit] at hp hx
  rw [List.pairwise_append] at hp
  rcases List.mem_append.1 hx with h | h
  · exact (hp.2.2 x h _ (List.mem_singleton_self _)).le
  · rw [List.mem_singleton.1 h]

/-- An increasing tuple of positive naturals has length at most its last entry. -/
theorem length_le_last {l : List ℕ} (hl : IsIncTuple l) : l.length ≤ l.getLast?.getD 0 := by
  have hnd : l.Nodup := hl.2.1.imp (fun h => ne_of_lt h)
  have hsub : l.toFinset ⊆ Finset.Icc 1 (l.getLast?.getD 0) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_Icc.2 ⟨hl.2.2 x hx, le_last_of_mem hl hx⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Nat.card_Icc] at this
  omega

theorem last_mem {l : List ℕ} (hl : IsIncTuple l) : l.getLast?.getD 0 ∈ l := by
  rw [List.getLast?_eq_some_getLast hl.1]
  exact List.getLast_mem _

theorem self_le_Fpr (F : ℕ → ℕ) (k : ℕ) : k ≤ Fpr F k := by
  unfold Fpr; omega

theorem caseB (F : ℕ → ℕ) (hF : IsGrowthFunction F) (T : L2 →L[ℂ] L2) (hT1 : ‖T‖ ≤ 1)
    (hT : IsFTight F (coeff T)) (hfisp : FISP0) (hb : IsBarrier (MinBad F T)) : False := by
  obtain ⟨Nstar, hN⟩ := hfisp (Fpr F) (Fpr_growth F) (MinBad F T) hb
  set K := Fpr F Nstar with hKdef
  have hT0 : ‖compress K T‖ ≤ 1 := (norm_compress_le K T).trans hT1
  have hT0t : IsFTight (Fpr F) (finCoeff (compress K T)) :=
    isFTight_mono (le_Fpr F) (isFTight_compress K hT)
  obtain ⟨l, hlB, hlt, v, w, hv, hw, hvt, hwt, hbd⟩ := hN (compress K T) hT0 hT0t
  obtain ⟨⟨hinc, hm2, hng⟩, -⟩ := hlB
  apply hng
  set a := l.getLast?.getD 0 with ha
  set m := l.length with hmdef
  have hma : m ≤ a := length_le_last hinc
  have haF : a ≤ Fpr F a := self_le_Fpr F a
  have haN : a < Nstar := hlt a (last_mem hinc)
  have hK : spread F a ≤ K := by
    have h1 : spread F a ≤ bound F a := by unfold bound; omega
    exact h1.trans ((bound_le_Fpr F a).trans ((Fpr_growth F).monotone haN.le))
  have hF' : ∀ k, 16 * (k + 1) ^ 2 ≤ Fpr F k := fun k => by
    have : 16 * (k + 1) ^ 2 ≤ bound F k := by unfold bound; omega
    exact this.trans (bound_le_Fpr F k)
  have hseq : ∀ u : Fin2 K, (fun i => (ext K u) i) = finSeq u := fun u => funext fun i => ext_apply K u i
  refine ⟨ext K v, ext K w, by rw [norm_ext, hv], by rw [norm_ext, hw], ?_, ?_, ?_⟩
  · rw [hseq]; exact isTupleTight_mono (le_Fpr F) hvt
  · rw [hseq]; exact isTupleTight_mono (le_Fpr F) hwt
  intro n hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hloc := localisation F (Fpr F) hF T hT1 hT hF' l hinc hm2 K hK v hv hvt n hn
  have h1 : ‖⟪(compress K T ^ n) v, w⟫_ℂ‖ ≤ 1 / (m : ℝ) := by
    refine (hbd n (by omega)).trans ?_
    apply one_div_le_one_div_of_le hmpos
    exact_mod_cast hma.trans haF
  have hsplit : ⟪(T ^ n) (ext K v), ext K w⟫_ℂ =
      ⟪ext K ((compress K T ^ n) v), ext K w⟫_ℂ -
        ⟪ext K ((compress K T ^ n) v) - (T ^ n) (ext K v), ext K w⟫_ℂ := by
    rw [inner_sub_left]; ring
  rw [hsplit, inner_ext_ext]
  calc ‖⟪(compress K T ^ n) v, w⟫_ℂ -
        ⟪ext K ((compress K T ^ n) v) - (T ^ n) (ext K v), ext K w⟫_ℂ‖
      ≤ ‖⟪(compress K T ^ n) v, w⟫_ℂ‖ +
        ‖⟪ext K ((compress K T ^ n) v) - (T ^ n) (ext K v), ext K w⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := by
        gcongr
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_ext, hw, mul_one]; exact hloc
    _ = 2 / (m : ℝ) := by ring

end TaoFinitaryISP.FISP.PartG
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
namespace TaoFinitaryISP.FISP
/-! ### Part G: case B (a barrier), by FISP0 at `Fpr F` -/
alias caseB := TaoFinitaryISP.FISP.PartG.caseB

theorem fisp0_imp_isp2_dev : FISP0 → ISP2 := by
  intro hfisp F hF T hT1 hT
  by_cases hb : IsBarrier (MinBad F T)
  · exact (caseB F hF T hT1 hT hfisp hb).elim
  · obtain ⟨N, hN, hno⟩ := exists_seq_of_not_barrier F T hb
    exact ⟨N, hN, caseA F hF T N hN (good_of_not_minBad F T N hN hno)⟩

/-! ## Direction ISP2 ⇒ FISP0 -/
/-! ### Part H: the limit argument -/

end TaoFinitaryISP.FISP
end

section
open scoped InnerProductSpace ENNReal NNReal
open Filter Topology
open TaoFinitaryISP
open TaoFinitaryISP.FISP
theorem solution : FISP0 → ISP2 := by
  exact TaoFinitaryISP.FISP.fisp0_imp_isp2_dev
end
