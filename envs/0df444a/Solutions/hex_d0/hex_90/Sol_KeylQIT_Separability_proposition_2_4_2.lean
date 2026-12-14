-- Prove2me | solution 1 for KeylQIT.Separability.proposition_2_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:49:12.969987+00:00
-- url     : https://prove2.me/submissions/52b334fd-4767-428b-9e3e-0aec7bc995ae

import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability

lemma w14_KeylQIT_Separability_proposition_2_4_2_hull_rep {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (x : E) (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  classical
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hx
  obtain ⟨s0, hs0⟩ := hne
  rw [convexHull_eq_union] at hx
  simp only [exists_prop, Set.mem_iUnion] at hx
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hx
  rw [Finset.mem_convexHull'] at ht₃
  obtain ⟨w, hw0, hw1, hwx⟩ := ht₃
  have hcard : t.card ≤ Module.finrank ℝ E + 1 := by
    have := ht₂.card_le_finrank_succ
    simpa using this.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  let e : t ↪ Fin (Module.finrank ℝ E + 1) :=
    t.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let w' : Fin (Module.finrank ℝ E + 1) → ℝ := Function.extend e (fun y => w y.1) 0
  let z : Fin (Module.finrank ℝ E + 1) → E := Function.extend e (fun y => y.1) (fun _ => s0)
  have hw'e : ∀ y : t, w' (e y) = w y.1 := fun y => e.injective.extend_apply _ _ y
  have hze : ∀ y : t, z (e y) = y.1 := fun y => e.injective.extend_apply _ _ y
  have hw'n : ∀ j, j ∉ Finset.univ.map e → w' j = 0 := by
    intro j hj
    have : ¬ ∃ y, e y = j := by
      rintro ⟨y, rfl⟩; exact hj (by simp)
    simp [w', Function.extend_apply' _ _ _ this]
  refine ⟨w', z, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ y, e y = j
    · obtain ⟨y, rfl⟩ := hj
      rw [hw'e]; exact hw0 _ y.2
    · simp [w', Function.extend_apply' _ _ _ hj]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun j _ hj => hw'n j hj),
      Finset.sum_map]
    simp only [hw'e]
    rw [Finset.sum_coe_sort t (fun y => w y)]
    exact hw1
  · intro j
    by_cases hj : ∃ y, e y = j
    · obtain ⟨y, rfl⟩ := hj
      rw [hze]; exact ht₁ y.2
    · simp [z, Function.extend_apply' _ _ _ hj, hs0]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun j _ hj => by rw [hw'n j hj, zero_smul]), Finset.sum_map]
    simp only [hw'e, hze]
    rw [Finset.sum_coe_sort t (fun y => w y • y)]
    exact hwx

lemma w14_KeylQIT_Separability_proposition_2_4_2_hull_compact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let K : Set ((Fin (Module.finrank ℝ E + 1) → ℝ) × (Fin (Module.finrank ℝ E + 1) → E)) :=
    stdSimplex ℝ (Fin (Module.finrank ℝ E + 1)) ×ˢ Set.pi Set.univ (fun _ => s)
  have hK : IsCompact K := (isCompact_stdSimplex _ _).prod (isCompact_univ_pi (fun _ => hs))
  let Φ : (Fin (Module.finrank ℝ E + 1) → ℝ) × (Fin (Module.finrank ℝ E + 1) → E) → E :=
    fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  have : convexHull ℝ s = Φ '' K := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨w, z, h0, h1, hz, hsum⟩ := w14_KeylQIT_Separability_proposition_2_4_2_hull_rep x hx
      exact ⟨(w, z), ⟨⟨h0, h1⟩, fun i _ => hz i⟩, hsum⟩
    · rintro x ⟨⟨w, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => h0 i) h1
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [this]
  exact hK.image hΦ

open scoped Matrix ComplexOrder

open scoped MatrixOrder in
lemma w14_KeylQIT_Separability_proposition_2_4_2_psd_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) : ∃ C : Matrix ι ι ℂ, A = Cᴴ * C := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.2 hA
  refine ⟨CFC.sqrt A, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose, hs.star_eq, CFC.sqrt_mul_sqrt_self A h0]

lemma w14_KeylQIT_Separability_proposition_2_4_2_density_compact {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact {a : Matrix ι ι ℂ | QAlgorithms.IsDensityMatrix a} := by
  have hS : IsCompact {C : Matrix ι ι ℂ | (Cᴴ * C).trace = 1} := by
    have hcl : IsClosed {C : Matrix ι ι ℂ | (Cᴴ * C).trace = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have hbox : IsCompact (Set.pi Set.univ (fun _ : ι => Set.pi Set.univ
        (fun _ : ι => Metric.closedBall (0 : ℂ) 1)) : Set (ι → ι → ℂ)) :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
    refine IsCompact.of_isClosed_subset hbox hcl ?_
    intro C hC i _ j _
    have key : ∑ x, ∑ y, Complex.normSq (C y x) = 1 := by
      have := congrArg Complex.re hC
      simpa [Matrix.trace, Matrix.mul_apply, Complex.normSq_apply] using this
    have h1 : Complex.normSq (C i j) ≤ 1 := by
      rw [← key]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun x => ∑ y, Complex.normSq (C y x))
        (fun x _ => Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _)) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun y => Complex.normSq (C y j))
        (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [mem_closedBall_zero_iff]
    have : ‖C i j‖ ^ 2 ≤ 1 := by rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (C i j)]
  have : {a : Matrix ι ι ℂ | QAlgorithms.IsDensityMatrix a}
      = (fun C : Matrix ι ι ℂ => Cᴴ * C) '' {C : Matrix ι ι ℂ | (Cᴴ * C).trace = 1} := by
    ext a
    constructor
    · rintro ⟨hp, ht⟩
      obtain ⟨C, rfl⟩ := w14_KeylQIT_Separability_proposition_2_4_2_psd_factor a hp
      exact ⟨C, ht, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨Matrix.posSemidef_conjTranspose_mul_self C, hC⟩
  rw [this]
  exact hS.image (by fun_prop)

theorem solution {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hent : ¬ QAlgorithms.Entanglement.IsSeparableDensity ρ) :
    ∃ A : Matrix (H × K) (H × K) ℂ, (ρ * A).trace < 0 ∧
      ∀ σ : Matrix (H × K) (H × K) ℂ,
        QAlgorithms.Entanglement.IsSeparableDensity σ → 0 ≤ (σ * A).trace := by
  classical
  let P : Set (Matrix (H × K) (H × K) ℂ) := (fun p : Matrix H H ℂ × Matrix K K ℂ => Matrix.kronecker p.1 p.2) ''
    ({a | QAlgorithms.IsDensityMatrix a} ×ˢ {b | QAlgorithms.IsDensityMatrix b})
  have hP : IsCompact P := by
    refine (w14_KeylQIT_Separability_proposition_2_4_2_density_compact.prod w14_KeylQIT_Separability_proposition_2_4_2_density_compact).image ?_
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
    fun_prop
  have hTc : IsClosed (convexHull ℝ P) := (w14_KeylQIT_Separability_proposition_2_4_2_hull_compact hP).isClosed
  -- structure of elements of the hull
  have hHerm : ∀ σ ∈ convexHull ℝ P, σᴴ = σ ∧ σ.trace = 1 := by
    have hconv : Convex ℝ {σ : (Matrix (H × K) (H × K) ℂ) | σᴴ = σ ∧ σ.trace = 1} := by
      intro x hx y hy a b _ _ hab
      refine ⟨?_, ?_⟩
      · simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hx.1, hy.1]
      · simp only [Matrix.trace_add, Matrix.trace_smul, hx.2, hy.2]
        rw [← add_smul, hab, one_smul]
    refine convexHull_min ?_ hconv
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show (Matrix.kroneckerMap _ a b)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, ha.1.1.eq, hb.1.1.eq]
      rfl
    · show (Matrix.kroneckerMap _ a b).trace = 1
      rw [Matrix.trace_kronecker, ha.2, hb.2, mul_one]
  have hsepT : ∀ σ : (Matrix (H × K) (H × K) ℂ), QAlgorithms.Entanglement.IsSeparableDensity σ → σ ∈ convexHull ℝ P := by
    rintro σ ⟨q, w, A, B, hw0, hw1, hAB, rfl⟩
    have := (convex_convexHull ℝ P).sum_mem (t := Finset.univ) (w := w)
      (z := fun j => Matrix.kronecker (A j) (B j)) (fun j _ => hw0 j) hw1
      (fun j _ => subset_convexHull ℝ P ⟨(A j, B j), ⟨(hAB j).1, (hAB j).2⟩, rfl⟩)
    simpa [Complex.coe_smul] using this
  have hρT : ρ ∉ convexHull ℝ P := by
    intro h
    obtain ⟨w, z, hw0, hw1, hz, hsum⟩ := w14_KeylQIT_Separability_proposition_2_4_2_hull_rep ρ h
    choose p hp hpz using hz
    refine hent ⟨_, w, fun i => (p i).1, fun i => (p i).2, hw0, hw1,
      fun i => ⟨(hp i).1, (hp i).2⟩, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.coe_smul, ← hpz i]
  have : LocallyConvexSpace ℝ (Matrix (H × K) (H × K) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ ((H × K) → (H × K) → ℂ))
  obtain ⟨f, u, hfu, hT⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ P) hTc hρT
  -- represent f as σ ↦ re tr (σ B)
  let Ψ : (Matrix (H × K) (H × K) ℂ) →ₗ[ℝ] Module.Dual ℝ (Matrix (H × K) (H × K) ℂ) :=
    LinearMap.mk₂ ℝ (fun (B σ : (Matrix (H × K) (H × K) ℂ)) => (σ * B).trace.re)
      (fun B B' σ => by simp [Matrix.mul_add, Matrix.trace_add])
      (fun c B σ => by simp [Matrix.mul_smul, Matrix.trace_smul])
      (fun B σ σ' => by simp [Matrix.add_mul, Matrix.trace_add])
      (fun c B σ => by simp [Matrix.smul_mul, Matrix.trace_smul])
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro B hB
    have h1 : ((Bᴴ * B).trace).re = 0 := by
      have := congrArg (fun g : Module.Dual ℝ (Matrix (H × K) (H × K) ℂ) => g Bᴴ) hB
      simpa [Ψ] using this
    have h2 := (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg
    have h3 : (Bᴴ * B).trace = 0 := by
      apply Complex.ext
      · simpa using h1
      · have := (Complex.le_def.1 h2).2
        simpa using this.symm
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h3
  have hsurj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := (Matrix (H × K) (H × K) ℂ))).symm).1 hinj
  obtain ⟨B, hB⟩ := hsurj (f : (Matrix (H × K) (H × K) ℂ) →ₗ[ℝ] ℝ)
  have hBf : ∀ σ : (Matrix (H × K) (H × K) ℂ), (σ * B).trace.re = f σ := by
    intro σ
    have := congrArg (fun g : Module.Dual ℝ (Matrix (H × K) (H × K) ℂ) => g σ) hB
    simpa [Ψ] using this
  let A : (Matrix (H × K) (H × K) ℂ) := (1 / 2 : ℂ) • (B + Bᴴ) - (u : ℂ) • (1 : (Matrix (H × K) (H × K) ℂ))
  have hval : ∀ σ : (Matrix (H × K) (H × K) ℂ), σᴴ = σ → σ.trace = 1 → (σ * A).trace = ((f σ - u : ℝ) : ℂ) := by
    intro σ hσ htr
    have h1 : (σ * Bᴴ).trace = star (σ * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσ]
      exact Matrix.trace_mul_comm _ _
    simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_add, Matrix.mul_one, htr, h1, ← hBf σ]
    apply Complex.ext <;> simp
    ring
  refine ⟨A, ?_, ?_⟩
  · rw [hval ρ hρ.1.1.eq hρ.2]
    have : f ρ - u < 0 := by linarith
    simpa using Complex.real_lt_real.2 this
  · intro σ hσ
    have hm := hsepT σ hσ
    rw [hval σ (hHerm σ hm).1 (hHerm σ hm).2]
    have : 0 ≤ f σ - u := by linarith [hT σ hm]
    simpa using Complex.real_le_real.2 this
