-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P06.supportDominatingState
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:40:49.577635+00:00
-- url     : https://prove2.me/submissions/f5b6609d-1628-47ad-9aa0-7d1b0c065c0a

import Definitions.hex_c5.hex_8e.Def_QAlgorithms_Papers_Independent_Claimed50_P06

noncomputable section
open MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P06

namespace E266

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Cm (A : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  Set.centralizer (A : Set (H →L[ℂ] H))

def K (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range fun x : Cm A => (x : H →L[ℂ] H) v)).topologicalClosure

lemma isClosed_K (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) : IsClosed (K A v : Set H) :=
  Submodule.isClosed_topologicalClosure _

instance instHOP (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) : (K A v).HasOrthogonalProjection :=
  haveI : CompleteSpace (K A v) := (isClosed_K A v).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

lemma mem_K_of (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (x : H →L[ℂ] H) (hx : x ∈ Cm A) :
    x v ∈ K A v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)

lemma self_mem_K (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) : v ∈ K A v := by
  have := mem_K_of A v 1 (by rw [Set.mem_centralizer_iff]; intro m _; simp)
  simpa using this

lemma K_le (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (L : Submodule ℂ H)
    (hL : IsClosed (L : Set H)) (h : ∀ x ∈ Cm A, x v ∈ L) : K A v ≤ L :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact h x x.2)) hL

lemma K_inv (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (x : H →L[ℂ] H) (hx : x ∈ Cm A) :
    ∀ u ∈ K A v, x u ∈ K A v := by
  intro u hu
  have : K A v ≤ Submodule.comap (x : H →ₗ[ℂ] H) (K A v) := by
    apply K_le
    · exact (isClosed_K A v).preimage x.continuous
    · intro y hy
      show x (y v) ∈ K A v
      have := mem_K_of A v (x * y) (Set.mul_mem_centralizer hx hy)
      simpa using this
  exact this hu

lemma K_le_of_mem (A : StarSubalgebra ℂ (H →L[ℂ] H)) (u v : H) (h : u ∈ K A v) :
    K A u ≤ K A v :=
  K_le A u _ (isClosed_K A v) (fun x hx => K_inv A v x hx u h)

lemma K_null (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : H) (a : H →L[ℂ] H) (ha : a ∈ A)
    (hv : a v = 0) : ∀ u ∈ K A v, a u = 0 := by
  have : K A v ≤ LinearMap.ker (a : H →ₗ[ℂ] H) := by
    apply K_le
    · exact (ContinuousLinearMap.isClosed_ker a)
    · intro x hx
      have h := (Set.mem_centralizer_iff.mp hx) a ha
      show a (x v) = 0
      have : (a * x) v = (x * a) v := by rw [h]
      simpa [hv] using this
  intro u hu
  exact this hu

lemma proj_comm (L : Submodule ℂ H) [L.HasOrthogonalProjection] (x : H →L[ℂ] H)
    (h1 : ∀ u ∈ L, x u ∈ L) (h2 : ∀ u ∈ L, (star x) u ∈ L) :
    L.starProjection * x = x * L.starProjection := by
  ext u
  show L.starProjection (x u) = x (L.starProjection u)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem L u)
  · intro w hw
    have : inner ℂ (x u - x (L.starProjection u)) w = inner ℂ (u - L.starProjection u) (star x w) := by
      rw [← map_sub, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [this]
    exact Submodule.starProjection_inner_eq_zero u _ (h2 w hw)

lemma star_mem_Cm (A : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H) (hx : x ∈ Cm A) :
    star x ∈ Cm A :=
by
  rw [Set.mem_centralizer_iff] at hx ⊢
  intro m hm
  have h := hx (star m) (star_mem hm)
  have h2 := congrArg star h
  simpa using h2.symm

lemma proj_mem (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hvn : IsVonNeumann A) (v : H) :
    (K A v).starProjection ∈ A := by
  rw [hvn]
  intro y hy
  exact proj_comm _ y (K_inv A v y hy) (K_inv A v _ (star_mem_Cm A y hy))

lemma vf_star_mul (v : H) (a : H →L[ℂ] H) :
    vectorFunctional v (star a * a) = ((‖a v‖ ^ 2 : ℝ) : ℂ) := by
  unfold vectorFunctional
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp


lemma sc_iff (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hvn : IsVonNeumann A)
    (rho sigma : A →L[ℂ] ℂ) (vr vs : H)
    (hr : ∀ a : A, rho a = vectorFunctional vr a)
    (hs : ∀ a : A, sigma a = vectorFunctional vs a) :
    SupportContained A rho sigma ↔ vr ∈ K A vs := by
  have key : ∀ (f : A →L[ℂ] ℂ) (v : H), (∀ a : A, f a = vectorFunctional v a) →
      ∀ a : A, f (star a * a) = ((‖(a : H →L[ℂ] H) v‖ ^ 2 : ℝ) : ℂ) := by
    intro f v hf a
    rw [hf]
    have := vf_star_mul v (a : H →L[ℂ] H)
    simpa using this
  have null : ∀ (f : A →L[ℂ] ℂ) (v : H), (∀ a : A, f a = vectorFunctional v a) →
      ∀ a : A, f (star a * a) = 0 ↔ (a : H →L[ℂ] H) v = 0 := by
    intro f v hf a
    rw [key f v hf a]
    simp
  constructor
  · intro h
    let P := (K A vs).starProjection
    have hP : P ∈ A := proj_mem A hvn vs
    let a : A := 1 - ⟨P, hP⟩
    have ha : (a : H →L[ℂ] H) = 1 - P := rfl
    have h1 : (a : H →L[ℂ] H) vs = 0 := by
      rw [ha]
      have : P vs = vs := (Submodule.starProjection_eq_self_iff).mpr (self_mem_K A vs)
      simp [this]
    have h2 := (null sigma vs hs a).mpr h1
    have h3 := h a h2
    have h4 := (null rho vr hr a).mp h3
    rw [ha] at h4
    have : P vr = vr := by
      have h5 : vr - P vr = 0 := by simpa using h4
      exact (sub_eq_zero.mp h5).symm
    rw [← this]
    exact Submodule.starProjection_apply_mem _ _
  · intro h a ha
    have h1 := (null sigma vs hs a).mp ha
    have h2 := K_null A vs a a.2 h1 vr h
    exact (null rho vr hr a).mpr h2

def mm (A : StarSubalgebra ℂ (H →L[ℂ] H)) (w v : H) : ℝ :=
  (inner ℂ w ((K A v).starProjection w)).re

lemma mm_le (A : StarSubalgebra ℂ (H →L[ℂ] H)) (w v : H) : mm A w v ≤ ‖w‖ ^ 2 := by
  unfold mm
  calc (inner ℂ w ((K A v).starProjection w)).re ≤ ‖inner ℂ w ((K A v).starProjection w)‖ :=
        Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖(K A v).starProjection w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * ‖w‖ := by
        gcongr
        exact Submodule.norm_starProjection_apply_le _ _
    _ = ‖w‖ ^ 2 := by ring

lemma mm_key (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hvn : IsVonNeumann A) (w : H)
    (hw : ∀ a : A, (a : H →L[ℂ] H) w = 0 → a = 0) (v1 v2 : H) (hle : K A v1 ≤ K A v2) :
    mm A w v1 ≤ mm A w v2 ∧ (mm A w v2 ≤ mm A w v1 → K A v2 ≤ K A v1) := by
  set P1 := (K A v1).starProjection with hP1
  set P2 := (K A v2).starProjection with hP2
  have s1 : star P1 = P1 := (isSelfAdjoint_starProjection _).star_eq
  have s2 : star P2 = P2 := (isSelfAdjoint_starProjection _).star_eq
  have i1 : P1 * P1 = P1 := (Submodule.isIdempotentElem_starProjection _).eq
  have i2 : P2 * P2 = P2 := (Submodule.isIdempotentElem_starProjection _).eq
  have h21 : P2 * P1 = P1 := by
    ext u
    show P2 (P1 u) = P1 u
    exact Submodule.starProjection_eq_self_iff.mpr (hle (Submodule.starProjection_apply_mem _ u))
  have h12 : P1 * P2 = P1 := by
    have := congrArg star h21
    simpa [s1, s2] using this
  let D : H →L[ℂ] H := P2 - P1
  have hD : star D * D = D := by
    show star (P2 - P1) * (P2 - P1) = P2 - P1
    rw [star_sub, s1, s2, sub_mul, mul_sub, mul_sub, i2, h21, h12, i1]
    abel
  have hDmem : D ∈ A := A.sub_mem (proj_mem A hvn v2) (proj_mem A hvn v1)
  have hnorm : ((‖D w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w (D w) := by
    have := vf_star_mul w D
    unfold vectorFunctional at this
    rw [hD] at this
    exact this.symm
  have hre : ‖D w‖ ^ 2 = mm A w v2 - mm A w v1 := by
    have := congrArg Complex.re hnorm
    rw [Complex.ofReal_re] at this
    rw [this]
    unfold mm
    show (inner ℂ w ((P2 - P1) w)).re = _
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  constructor
  · have : 0 ≤ ‖D w‖ ^ 2 := by positivity
    linarith
  · intro h
    have h0 : ‖D w‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    have h1 : D w = 0 := by simpa using h0
    have h2 := hw ⟨D, hDmem⟩ h1
    have h3 : D = 0 := congrArg Subtype.val h2
    have h4 : P2 = P1 := sub_eq_zero.mp h3
    intro u hu
    have : P2 u = u := Submodule.starProjection_eq_self_iff.mpr hu
    rw [← this, h4]
    exact Submodule.starProjection_apply_mem _ _


lemma summ_aux (A : StarSubalgebra ℂ (H →L[ℂ] H)) (r : ℕ → (A →L[ℂ] ℂ))
    (hb : ∀ n, ‖r n‖ ≤ 1) : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) • r n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) ?_ ?_
    · simpa [pow_succ] using (summable_geometric_two.mul_right (1 / 2 : ℝ))
    · intro n
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) ^ (n + 1) * ‖r n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := by
            gcongr; exact hb n
        _ = _ := by ring

lemma tsum_mem' (A : StarSubalgebra ℂ (H →L[ℂ] H)) (S : Set (A →L[ℂ] ℂ))
    (hcl : IsClosed S) (hconv : Convex ℝ S) (r : ℕ → (A →L[ℂ] ℂ)) (hr : ∀ n, r n ∈ S)
    (hb : ∀ n, ‖r n‖ ≤ 1) :
    (∑' n, ((1 / 2 : ℝ) ^ (n + 1)) • r n) ∈ S := by
  have hsum := summ_aux A r hb
  have hwsum : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1),
      (if i < N then (1 / 2 : ℝ) ^ (i + 1) else (1 / 2 : ℝ) ^ N) = 1 := by
    intro N
    rw [Finset.sum_range_succ, if_neg (lt_irrefl N)]
    have : ∑ i ∈ Finset.range N, (if i < N then (1 / 2 : ℝ) ^ (i + 1) else (1 / 2 : ℝ) ^ N)
        = ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Finset.mem_range.mp hi)]
    rw [this]
    clear this
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by ring
      linarith
  have hq : ∀ N : ℕ, (∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ (i + 1)) • r i
      + ((1 / 2 : ℝ) ^ N) • r N) ∈ S := by
    intro N
    have := hconv.sum_mem (t := Finset.range (N + 1))
      (w := fun i => if i < N then (1 / 2 : ℝ) ^ (i + 1) else (1 / 2 : ℝ) ^ N) (z := r)
      (fun i _ => by split_ifs <;> positivity) (hwsum N) (fun i _ => hr i)
    rw [Finset.sum_range_succ] at this
    rw [if_neg (lt_irrefl N)] at this
    convert this using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_range.mp hi)]
  apply hcl.mem_of_tendsto (b := Filter.atTop) (f := fun N => ∑ i ∈ Finset.range N,
      ((1 / 2 : ℝ) ^ (i + 1)) • r i + ((1 / 2 : ℝ) ^ N) • r N)
  · have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) • r N) Filter.atTop (nhds 0) := by
      apply squeeze_zero_norm (a := fun N : ℕ => (1 / 2 : ℝ) ^ N)
      · intro N
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) ^ N * ‖r N‖ ≤ (1 / 2 : ℝ) ^ N * 1 := by gcongr; exact hb N
          _ = _ := by ring
      · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.add h2
  · exact Filter.Eventually.of_forall hq


lemma ev_hasSum (A : StarSubalgebra ℂ (H →L[ℂ] H)) (r : ℕ → (A →L[ℂ] ℂ))
    (hsum : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) • r n)) (b : A) :
    HasSum (fun n => (((1 / 2 : ℝ) ^ (n + 1)) • r n) b) ((∑' n, ((1 / 2 : ℝ) ^ (n + 1)) • r n) b) := by
  have h := hsum.hasSum
  let f : (A →L[ℂ] ℂ) →+ ℂ := (ContinuousLinearMap.apply ℂ ℂ b).toLinearMap.toAddMonoidHom
  have hf : Continuous f := (ContinuousLinearMap.apply ℂ ℂ b).continuous
  exact h.map f hf


theorem main (A : StarSubalgebra ℂ (H →L[ℂ] H)) (form : StandardForm A)
    (hSF : IsSigmaFinite A) (S : Set (A →L[ℂ] ℂ)) (hne : S.Nonempty)
    (hcl : IsClosed S) (hconv : Convex ℝ S) (hst : ∀ rho ∈ S, IsNormalState A rho) :
    ∃ sigma ∈ S, ∀ rho ∈ S, SupportContained A rho sigma := by
  classical
  have hvn := form.vonNeumann
  obtain ⟨φ, ⟨w, hw1, hφ⟩, hfaith⟩ := hSF
  have hwf : ∀ a : A, (a : H →L[ℂ] H) w = 0 → a = 0 := by
    intro a ha
    apply hfaith
    rw [hφ, show ((star a * a : A) : H →L[ℂ] H) = star (a : H →L[ℂ] H) * a from rfl,
      vf_star_mul, ha]
    simp
  let vec : (A →L[ℂ] ℂ) → H := fun ρ => if h : IsNormalState A ρ then h.choose else 0
  have hvec : ∀ ρ ∈ S, ‖vec ρ‖ = 1 ∧ ∀ a : A, ρ a = vectorFunctional (vec ρ) a := by
    intro ρ hρ
    have h := hst ρ hρ
    simp only [vec, dif_pos h]
    exact h.choose_spec
  have sc : ∀ ρ ∈ S, ∀ σ ∈ S, SupportContained A ρ σ ↔ vec ρ ∈ K A (vec σ) :=
    fun ρ hρ σ hσ => sc_iff A hvn ρ σ _ _ (hvec ρ hρ).2 (hvec σ hσ).2
  have rsq : ∀ ρ ∈ S, ∀ a : A,
      ρ (star a * a) = ((‖(a : H →L[ℂ] H) (vec ρ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ρ hρ a
    rw [(hvec ρ hρ).2, show ((star a * a : A) : H →L[ℂ] H) = star (a : H →L[ℂ] H) * a from rfl,
      vf_star_mul]
  let mS : (A →L[ℂ] ℂ) → ℝ := fun ρ => mm A w (vec ρ)
  have hbdd : BddAbove (Set.range fun ρ : S => mS ρ) :=
    ⟨‖w‖ ^ 2, by rintro _ ⟨ρ, rfl⟩; exact mm_le A w _⟩
  haveI : Nonempty S := hne.to_subtype
  set M := ⨆ ρ : S, mS ρ with hM
  have hle : ∀ ρ ∈ S, mS ρ ≤ M := fun ρ hρ => le_ciSup hbdd ⟨ρ, hρ⟩
  have hex : ∀ n : ℕ, ∃ ρ ∈ S, M - 1 / ((n : ℝ) + 1) < mS ρ := by
    intro n
    have : M - 1 / ((n : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨⟨ρ, hρ⟩, h⟩ := exists_lt_of_lt_ciSup this
    exact ⟨ρ, hρ, h⟩
  choose r hrS hrM using hex
  have hnorm : ∀ ρ ∈ S, ‖ρ‖ ≤ 1 := by
    intro ρ hρ
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => ?_)
    rw [(hvec ρ hρ).2 a]
    unfold vectorFunctional
    have hn := (hvec ρ hρ).1
    calc ‖inner ℂ (vec ρ) ((a : H →L[ℂ] H) (vec ρ))‖
        ≤ ‖vec ρ‖ * ‖(a : H →L[ℂ] H) (vec ρ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖vec ρ‖ * (‖(a : H →L[ℂ] H)‖ * ‖vec ρ‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = 1 * ‖a‖ := by rw [hn]; simp
  have hrb : ∀ n, ‖r n‖ ≤ 1 := fun n => hnorm _ (hrS n)
  have hσS := tsum_mem' A S hcl hconv r hrS hrb
  set σ := ∑' n, ((1 / 2 : ℝ) ^ (n + 1)) • r n with hσ
  have hsum := summ_aux A r hrb
  have hev : ∀ b : A, HasSum (fun n => (((1 / 2 : ℝ) ^ (n + 1)) • r n) b) (σ b) :=
    fun b => ev_hasSum A r hsum b
  have hSC : ∀ n, SupportContained A (r n) σ := by
    intro n a ha
    have h1 := Complex.hasSum_re (hev (star a * a))
    rw [ha] at h1
    have h2 : ∀ k, (((1 / 2 : ℝ) ^ (k + 1)) • r k) (star a * a)
        = (((1 / 2 : ℝ) ^ (k + 1) * ‖(a : H →L[ℂ] H) (vec (r k))‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [ContinuousLinearMap.smul_apply, rsq _ (hrS k), Complex.real_smul]
      push_cast; ring
    simp only [h2, Complex.ofReal_re, Complex.zero_re] at h1
    have h3 := (hasSum_zero_iff_of_nonneg (fun k => by positivity)).mp h1
    have h4 := congrFun h3 n
    simp only [Pi.zero_apply] at h4
    rw [rsq _ (hrS n)]
    have : ‖(a : H →L[ℂ] H) (vec (r n))‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h (by positivity)
      · exact h
    rw [this]; simp
  have hmσ : M ≤ mS σ := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have h1 := hrM n
    have h2 : mS (r n) ≤ mS σ := by
      have := (sc _ (hrS n) σ hσS).mp (hSC n)
      exact (mm_key A hvn w hwf _ _ (K_le_of_mem A _ _ this)).1
    linarith
  refine ⟨σ, hσS, fun ρ hρ => ?_⟩
  set τ : A →L[ℂ] ℂ := (1 / 2 : ℝ) • σ + (1 / 2 : ℝ) • ρ with hτ
  have hτS : τ ∈ S := hconv hσS hρ (by norm_num) (by norm_num) (by norm_num)
  have hnull : ∀ a : A, τ (star a * a) = 0 →
      (‖(a : H →L[ℂ] H) (vec σ)‖ ^ 2 = 0 ∧ ‖(a : H →L[ℂ] H) (vec ρ)‖ ^ 2 = 0) := by
    intro a ha
    have : τ (star a * a) = ((((1 / 2 : ℝ) * ‖(a : H →L[ℂ] H) (vec σ)‖ ^ 2
        + (1 / 2 : ℝ) * ‖(a : H →L[ℂ] H) (vec ρ)‖ ^ 2 : ℝ)) : ℂ) := by
      rw [hτ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, rsq _ hσS, rsq _ hρ, Complex.real_smul, Complex.real_smul]
      push_cast; ring
    rw [this] at ha
    have ha' : (1 / 2 : ℝ) * ‖(a : H →L[ℂ] H) (vec σ)‖ ^ 2
        + (1 / 2 : ℝ) * ‖(a : H →L[ℂ] H) (vec ρ)‖ ^ 2 = 0 := by exact_mod_cast ha
    constructor <;> nlinarith [sq_nonneg ‖(a : H →L[ℂ] H) (vec σ)‖, sq_nonneg ‖(a : H →L[ℂ] H) (vec ρ)‖]
  have hSCσ : SupportContained A σ τ := by
    intro a ha
    rw [rsq _ hσS, (hnull a ha).1]; simp
  have hSCρ : SupportContained A ρ τ := by
    intro a ha
    rw [rsq _ hρ, (hnull a ha).2]; simp
  have h1 : vec σ ∈ K A (vec τ) := (sc _ hσS _ hτS).mp hSCσ
  have h2 : vec ρ ∈ K A (vec τ) := (sc _ hρ _ hτS).mp hSCρ
  have hk := mm_key A hvn w hwf _ _ (K_le_of_mem A _ _ h1)
  have h3 : K A (vec τ) ≤ K A (vec σ) := hk.2 (by
    have := hle τ hτS
    exact le_trans this hmσ)
  have h4 : vec ρ ∈ K A (vec σ) := h3 h2
  exact (sc _ hρ _ hσS).mpr h4

end E266

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (_form : StandardForm A)
    (hSigmaFinite : IsSigmaFinite A)
    (S : Set (A →L[ℂ] ℂ)) (hNonempty : S.Nonempty)
    (hClosed : IsClosed S) (hConvex : Convex ℝ S)
    (hStates : ∀ rho ∈ S, IsNormalState A rho) :
    ∃ sigma ∈ S, ∀ rho ∈ S, SupportContained A rho sigma :=
  E266.main A _form hSigmaFinite S hNonempty hClosed hConvex hStates
