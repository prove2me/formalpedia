-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.optimization_geometry
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:59:43.903282+00:00
-- url     : https://prove2.me/submissions/b0ee6e9f-b418-4e4c-b603-21fb0076dd46

import Definitions.hex_0c.hex_7b.Def_QuantumSepPoly_Frobenius_DiskNet

set_option autoImplicit false

open QuantumSepPoly.Frobenius

namespace OG

open scoped BigOperators

lemma sum_embed {ι : Type*} [Fintype ι] {N : ℕ} {M : Type*} [AddCommMonoid M] (e : ι ↪ Fin N)
    (g : Fin N → M) (hg : ∀ j, j ∉ Set.range e → g j = 0) : ∑ j, g j = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hg
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))

lemma isCompact_convexHull' {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set m := Module.finrank ℝ E
  let K : Set ((Fin (m+1) → ℝ) × (Fin (m+1) → E)) :=
    stdSimplex ℝ (Fin (m+1)) ×ˢ Set.univ.pi (fun _ => s)
  have hK : IsCompact K := (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hs))
  have hf : Continuous (fun p : (Fin (m+1) → ℝ) × (Fin (m+1) → E) => ∑ i, p.1 i • p.2 i) := by
    fun_prop
  have heq : convexHull ℝ s =
      (fun p : (Fin (m+1) → ℝ) × (Fin (m+1) → E) => ∑ i, p.1 i • p.2 i) '' K := by
    ext x; constructor
    · intro hx
      obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ m + 1 := by
        have h1 := hai.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m := Submodule.finrank_le _
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (m+1))
        (by rw [Fintype.card_fin]; exact hcard)
      let w' : Fin (m+1) → ℝ := Function.extend e w 0
      let z' : Fin (m+1) → E := Function.extend e z (fun _ => z₀)
      have hw'e : ∀ i, w' (e i) = w i := fun i => e.injective.extend_apply _ _ _
      have hz'e : ∀ i, z' (e i) = z i := fun i => e.injective.extend_apply _ _ _
      have hw'n : ∀ j, j ∉ Set.range e → w' j = 0 := by
        intro j hj
        show Function.extend e w 0 j = 0
        rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj ⟨i, hi⟩)]; rfl
      have hz'n : ∀ j, j ∉ Set.range e → z' j = z₀ := by
        intro j hj
        show Function.extend e z (fun _ => z₀) j = z₀
        rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hj ⟨i, hi⟩)]
      refine ⟨(w', z'), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · show 0 ≤ w' j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj; rw [hw'e]; exact (hw0 i).le
        · rw [hw'n j hj]
      · show ∑ j, w' j = 1
        rw [sum_embed e w' hw'n]; simp only [hw'e]; exact hw1
      · show z' j ∈ s
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj; rw [hz'e]; exact hzs ⟨i, rfl⟩
        · rw [hz'n j hj]; exact hz₀
      · show ∑ j, w' j • z' j = x
        rw [sum_embed e (fun j => w' j • z' j) (fun j hj => by simp only [hw'n j hj, zero_smul])]
        simp only [hw'e, hz'e]; exact hx
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [heq]; exact hK.image hf

end OG


namespace OG

open scoped BigOperators ComplexOrder

variable {d : ℕ}

lemma cont_vecSq : Continuous (vecSq : Vec d → ℝ) := by
  unfold vecSq; fun_prop

lemma cont_pd : Continuous (fun p : Vec d × Vec d => productDensity p.1 p.2) := by
  unfold productDensity QuantumSepPoly.Frobenius.pure tensorVec
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fun_prop

lemma cont_pv (M : Bip d) : Continuous (fun p : Vec d × Vec d => productValue M p.1 p.2) := by
  unfold productValue tensorVec
  fun_prop

lemma cont_Q (M : Bip d) : Continuous (fun p : Vec d × Vec d => Q M p.1 p.2) := by
  unfold Q
  exact (cont_pv M).div_const _

lemma norm_sq_le_vecSq (x : Vec d) (i : Fin d) : ‖x i‖ ^ 2 ≤ vecSq x := by
  unfold vecSq
  exact Finset.single_le_sum (f := fun a => ‖x a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ i)

lemma sphere_compact (c : ℝ) : IsCompact {x : Vec d | vecSq x = c} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq cont_vecSq continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := Real.sqrt |c|)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have h1 := norm_sq_le_vecSq x i
    rw [Set.mem_setOf_eq.mp hx] at h1
    have := Real.abs_le_sqrt (h1.trans (le_abs_self c))
    rwa [abs_of_nonneg (norm_nonneg _)] at this

lemma bsphere_compact (c κ : ℝ) :
    IsCompact {x : Vec d | vecSq x = c ∧ AmplitudeBound κ x} := by
  apply (sphere_compact (d := d) c).of_isClosed_subset
  · have h2 : IsClosed {x : Vec d | AmplitudeBound κ x} := by
      simp only [AmplitudeBound, Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_norm.comp (continuous_apply i))
        continuous_const
    exact (isClosed_eq cont_vecSq continuous_const).inter h2
  · intro x hx; exact hx.1

def Gset (d : ℕ) : Set (Bip d) :=
  {R | ∃ x y : Vec d, vecSq x = 1 ∧ vecSq y = 1 ∧ R = productDensity x y}

lemma Gset_eq : Gset d = (fun p : Vec d × Vec d => productDensity p.1 p.2) ''
    ({x : Vec d | vecSq x = 1} ×ˢ {x : Vec d | vecSq x = 1}) := by
  ext R; constructor
  · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, y, hx, hy, rfl⟩

lemma Gset_compact : IsCompact (Gset d) := by
  rw [Gset_eq]; exact ((sphere_compact 1).prod (sphere_compact 1)).image cont_pd

lemma Sep_compact : IsCompact (Sep d) := isCompact_convexHull' Gset_compact

lemma vecSq_first (hd : 0 < d) : vecSq (firstVector d) = 1 := by
  unfold vecSq firstVector
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma Gset_nonempty (hd : 0 < d) : (Gset d).Nonempty :=
  ⟨_, firstVector d, firstVector d, vecSq_first hd, vecSq_first hd, rfl⟩

lemma Sep_nonempty (hd : 0 < d) : (Sep d).Nonempty :=
  (Gset_nonempty hd).mono (subset_convexHull ℝ _)

lemma trace_pd (x y : Vec d) : (productDensity x y).trace = ((vecSq x * vecSq y : ℝ) : ℂ) := by
  unfold productDensity QuantumSepPoly.Frobenius.pure tensorVec vecSq Matrix.trace
  simp only [Matrix.diag]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', show x a * y b * (star (x a) * star (y b)) = (x a * star (x a)) * (y b * star (y b))
    by ring]
  have h : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    show z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, h]; push_cast; ring

lemma density_of_Gset {R : Bip d} (hR : R ∈ Gset d) : IsDensity R := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [productDensity, QuantumSepPoly.Frobenius.pure, Matrix.conjTranspose_apply, mul_comm]
  · have : productDensity x y = Matrix.vecMulVec (tensorVec x y) (star (tensorVec x y)) := rfl
    rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _
  · rw [trace_pd, hx, hy]; norm_num

lemma density_convex : Convex ℝ {R : Bip d | IsDensity R} := by
  intro R1 h1 R2 h2 a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h1.1, h2.1]
    simp
  · have e1 : a • R1 = (a : ℂ) • R1 := by ext i j; simp [Complex.real_smul]
    have e2 : b • R2 = (b : ℂ) • R2 := by ext i j; simp [Complex.real_smul]
    rw [e1, e2]
    exact (h1.2.1.smul (by exact_mod_cast ha)).add (h2.2.1.smul (by exact_mod_cast hb))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1.2.2, h2.2.2]
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hab

lemma Sep_density {R : Bip d} (hR : R ∈ Sep d) : IsDensity R :=
  convexHull_min (fun _ h => density_of_Gset h) density_convex hR

end OG


namespace OG

open scoped BigOperators ComplexOrder

variable {d : ℕ}

def fM (M : Bip d) (R : Bip d) : ℝ := (M * R).trace.re

lemma cont_fM (M : Bip d) : Continuous (fM M) := by
  unfold fM
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)

lemma fM_affine (M : Bip d) (R1 R2 : Bip d) (a b : ℝ) :
    fM M (a • R1 + b • R2) = a * fM M R1 + b * fM M R2 := by
  unfold fM
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re]
  simp [smul_eq_mul]

lemma halfspace_convex (M : Bip d) (c : ℝ) : Convex ℝ {R : Bip d | fM M R ≤ c} := by
  intro R1 h1 R2 h2 a b ha hb hab
  show fM M (a • R1 + b • R2) ≤ c
  rw [fM_affine]
  have h1' : fM M R1 ≤ c := h1
  have h2' : fM M R2 ≤ c := h2
  calc a * fM M R1 + b * fM M R2 ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left h1' ha) (mul_le_mul_of_nonneg_left h2' hb)
    _ = c := by rw [← add_mul, hab, one_mul]

lemma fM_pd (M : Bip d) (x y : Vec d) : fM M (productDensity x y) = productValue M x y := by
  unfold fM productValue productDensity QuantumSepPoly.Frobenius.pure Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma support_part (hd : 0 < d) (M : Bip d) :
    ∃ x y : Vec d, vecSq x = 1 ∧ vecSq y = 1 ∧ productDensity x y ∈ Sep d ∧
      support M = productValue M x y ∧ (∀ R ∈ Sep d, (M * R).trace.re ≤ support M) := by
  obtain ⟨R0, hR0, hmax⟩ := Gset_compact.exists_isMaxOn (Gset_nonempty hd) (cont_fM M).continuousOn
  obtain ⟨x, y, hx, hy, rfl⟩ := hR0
  have hall : ∀ R ∈ Sep d, fM M R ≤ fM M (productDensity x y) := by
    intro R hR
    exact convexHull_min (fun S hS => (hmax hS : fM M S ≤ _)) (halfspace_convex M _) hR
  have hsup : support M = fM M (productDensity x y) := by
    unfold support
    apply IsGreatest.csSup_eq
    refine ⟨⟨productDensity x y, subset_convexHull ℝ _ ⟨x, y, hx, hy, rfl⟩, rfl⟩, ?_⟩
    rintro v ⟨R, hR, rfl⟩
    exact hall R hR
  refine ⟨x, y, hx, hy, subset_convexHull ℝ _ ⟨x, y, hx, hy, rfl⟩, ?_, ?_⟩
  · rw [hsup, fM_pd]
  · intro R hR; rw [hsup]; exact hall R hR

lemma dist_part (hd : 0 < d) (R : Bip d) :
    ∃ S ∈ Sep d, distanceSep R = frob (R - S) ∧ ∀ T ∈ Sep d, distanceSep R ≤ frob (R - T) := by
  have hcont : Continuous (fun S : Bip d => frob (R - S)) := by
    unfold frob; fun_prop
  obtain ⟨S, hS, hmin⟩ := Sep_compact.exists_isMinOn (Sep_nonempty hd) hcont.continuousOn
  have heq : distanceSep R = frob (R - S) := by
    unfold distanceSep
    apply IsLeast.csInf_eq
    refine ⟨⟨S, hS, rfl⟩, ?_⟩
    rintro v ⟨T, hT, rfl⟩
    exact hmin hT
  exact ⟨S, hS, heq, fun T hT => heq ▸ hmin hT⟩

lemma ones_vec : vecSq (fun _ : Fin d => (1 : ℂ)) = d := by
  unfold vecSq
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

lemma max_on_prod {K : Set (Vec d)} (hK : IsCompact K) (hne : K.Nonempty)
    (f : Vec d → Vec d → ℝ) (hf : Continuous (fun p : Vec d × Vec d => f p.1 p.2)) :
    ∃ x ∈ K, ∃ y ∈ K, ∀ x' ∈ K, ∀ y' ∈ K, f x' y' ≤ f x y := by
  obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hne.prod hne) hf.continuousOn
  exact ⟨p.1, hp.1, p.2, hp.2, fun x' hx' y' hy' => hmax (Set.mk_mem_prod hx' hy')⟩

lemma sphere_part (M : Bip d) :
    ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧ sphereValue M = Q M x y := by
  obtain ⟨x, hx, y, hy, hmax⟩ := max_on_prod (sphere_compact (d := d) (d : ℝ))
    ⟨fun _ => (1 : ℂ), ones_vec⟩ (Q M) (cont_Q M)
  refine ⟨x, y, hx, hy, ?_⟩
  unfold sphereValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, y, hx, hy, rfl⟩, ?_⟩
  rintro v ⟨x', y', hx', hy', rfl⟩
  exact hmax x' hx' y' hy'

lemma bsphere_part (M : Bip d) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧ AmplitudeBound κ x ∧ AmplitudeBound κ y ∧
      boundedSphereValue M κ = Q M x y := by
  have h1 : AmplitudeBound κ (fun _ : Fin d => (1 : ℂ)) := fun i => by
    show ‖(1 : ℂ)‖ ≤ κ
    rw [norm_one]; exact hκ
  obtain ⟨x, hx, y, hy, hmax⟩ := max_on_prod (bsphere_compact (d := d) (d : ℝ) κ)
    ⟨fun _ => (1 : ℂ), ones_vec, h1⟩ (Q M) (cont_Q M)
  refine ⟨x, y, hx.1, hy.1, hx.2, hy.2, ?_⟩
  unfold boundedSphereValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, y, hx.1, hy.1, hx.2, hy.2, rfl⟩, ?_⟩
  rintro v ⟨x', y', hx', hy', ha', hb', rfl⟩
  exact hmax x' ⟨hx', ha'⟩ y' ⟨hy', hb'⟩

lemma disc_part (M : Bip d) (lam : ℝ) (E : Finset ℂ) (hE : E.Nonempty) :
    ∃ x y : Vec d, (∀ i, x i ∈ E) ∧ (∀ i, y i ∈ E) ∧
      discreteValue M lam E = penalty M lam x y := by
  classical
  let T : Finset (Vec d) := Fintype.piFinset (fun _ => E)
  have hT : T.Nonempty := by
    obtain ⟨e, he⟩ := hE; exact ⟨fun _ => e, Fintype.mem_piFinset.2 fun _ => he⟩
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
    Finset.exists_max_image (T ×ˢ T) (fun p => penalty M lam p.1 p.2) (hT.product hT)
  rw [Finset.mem_product] at hxy
  have hx : ∀ i, x i ∈ E := Fintype.mem_piFinset.1 hxy.1
  have hy : ∀ i, y i ∈ E := Fintype.mem_piFinset.1 hxy.2
  refine ⟨x, y, hx, hy, ?_⟩
  unfold discreteValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, y, hx, hy, rfl⟩, ?_⟩
  rintro v ⟨x', y', hx', hy', rfl⟩
  exact hmax (x', y') (Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 hx', Fintype.mem_piFinset.2 hy'⟩)

end OG

theorem solution (d : ℕ) (hd : 0 < d) :
    (Sep d).Nonempty ∧ IsCompact (Sep d) ∧
    (∀ R ∈ Sep d, IsDensity R) ∧
    (∀ M : Bip d, M.IsHermitian →
      ∃ x y : Vec d, vecSq x = 1 ∧ vecSq y = 1 ∧
        productDensity x y ∈ Sep d ∧ support M = productValue M x y ∧
        (∀ R ∈ Sep d, (M*R).trace.re ≤ support M)) ∧
    (∀ R : Bip d, ∃ S ∈ Sep d, distanceSep R = frob (R-S) ∧
      ∀ T ∈ Sep d, distanceSep R ≤ frob (R-T)) ∧
    (∀ (M : Bip d) (κ : ℝ), 1 ≤ κ →
      (∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧ sphereValue M = Q M x y) ∧
      (∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧ AmplitudeBound κ x ∧ AmplitudeBound κ y ∧
        boundedSphereValue M κ = Q M x y)) ∧
    (∀ (M : Bip d) (lam : ℝ) (E : Finset ℂ), E.Nonempty →
      ∃ x y : Vec d, (∀ i, x i ∈ E) ∧ (∀ i, y i ∈ E) ∧
        discreteValue M lam E = penalty M lam x y) :=
  ⟨OG.Sep_nonempty hd, OG.Sep_compact, fun _ hR => OG.Sep_density hR,
    fun M _ => OG.support_part hd M, fun R => OG.dist_part hd R,
    fun M κ hκ => ⟨OG.sphere_part M, OG.bsphere_part M κ hκ⟩,
    fun M lam E hE => OG.disc_part M lam E hE⟩
