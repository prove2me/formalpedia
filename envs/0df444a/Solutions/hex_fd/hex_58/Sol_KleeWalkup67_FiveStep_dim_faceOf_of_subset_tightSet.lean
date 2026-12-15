-- Prove2me | solution 1 for KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:51:45.648875+00:00
-- url     : https://prove2.me/submissions/f4ea5db0-1e7b-478f-ac1c-351e12060c0a

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- At a simple vertex, the face cut out by a set `J` of tight rows has dimension
`d - |J|`. -/
theorem dim_faceOf_of_subset_tightSet_aux {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (J : Finset (Fin n)) (hJ : ∀ i ∈ J, i ∈ TightSet a b v) :
    dim (faceOf a b J) = d - J.card := by
  classical
  set Tv : Finset (Fin n) := (Set.toFinite (TightSet a b v)).toFinset with hTvdef
  have hTvmem : ∀ i, i ∈ Tv ↔ i ∈ TightSet a b v := fun i =>
    (Set.toFinite (TightSet a b v)).mem_toFinset
  have hTvcard : Tv.card = d := by
    have h := hS.2 v hv
    have h2 : (Set.toFinite (TightSet a b v)).toFinset.card = (TightSet a b v).ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    rw [hTvdef, h2, h]
  have hJsub : J ⊆ Tv := fun i hi => (hTvmem i).mpr (hJ i hi)
  -- the tight normals are independent: the inner-product map on Tv is bijective
  let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ({i : Fin n // i ∈ Tv} → ℝ) :=
    { toFun := fun y i => ⟪a i.1, y⟫
      map_add' := fun x y => by funext i; simp [inner_add_right]
      map_smul' := fun c x => by funext i; simp [inner_smul_right] }
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    refine Hirsch.vertex_tight_rows_span d n a b v hv y ?_
    intro j hj
    have hmem : j ∈ Tv := (hTvmem j).mpr hj
    have := congrFun hy ⟨j, hmem⟩
    simpa [Φ] using this
  have hΦsurj : Function.Surjective Φ := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
        Module.finrank ℝ ({i : Fin n // i ∈ Tv} → ℝ) := by
      have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
      have h2 : Module.finrank ℝ ({i : Fin n // i ∈ Tv} → ℝ) = Tv.card := by
        simp [Module.finrank_pi, Fintype.card_coe]
      rw [h1, h2, hTvcard]
    have hrange : Module.finrank ℝ (LinearMap.range Φ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [LinearMap.finrank_range_of_inj hΦinj]
    have htop : LinearMap.range Φ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hrange, hfin]
    intro f
    exact LinearMap.range_eq_top.mp htop f
  -- the map on J and its kernel
  let Ψ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ({i : Fin n // i ∈ J} → ℝ) :=
    { toFun := fun y i => ⟪a i.1, y⟫
      map_add' := fun x y => by funext i; simp [inner_add_right]
      map_smul' := fun c x => by funext i; simp [inner_smul_right] }
  have hΨsurj : Function.Surjective Ψ := by
    intro f
    have hg : ∃ g : ({i : Fin n // i ∈ Tv} → ℝ), ∀ (i : Fin n) (hi : i ∈ J), g ⟨i, hJsub hi⟩ = f ⟨i, hi⟩ := by
      refine ⟨fun i => if h : i.1 ∈ J then f ⟨i.1, h⟩ else 0, ?_⟩
      intro i hi
      simp [hi]
    obtain ⟨g, hg⟩ := hg
    obtain ⟨y, hy⟩ := hΦsurj g
    refine ⟨y, ?_⟩
    funext i
    have := congrFun hy ⟨i.1, hJsub i.2⟩
    rw [hg i.1 i.2] at this
    simpa [Φ, Ψ] using this
  have hker_eq : LinearMap.ker Ψ =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i ∈ J, ⟪a i, y⟫ = 0} := by
    ext y
    simp only [LinearMap.mem_ker, Set.mem_setOf_eq]
    constructor
    · intro hy i hi
      have := congrFun hy ⟨i, hi⟩
      simpa [Ψ] using this
    · intro hy
      funext i
      simpa [Ψ] using hy i.1 i.2
  have hker_fin : Module.finrank ℝ (LinearMap.ker Ψ) = d - J.card := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨsurj
    rw [hrange, finrank_top] at hrank
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    have hJfin : Module.finrank ℝ ({i : Fin n // i ∈ J} → ℝ) = J.card := by
      simp [Module.finrank_pi, Fintype.card_coe]
    rw [hE, hJfin] at hrank
    omega
  -- upper bound: the direction of the affine hull is contained in ker Ψ
  have hupper : Module.finrank ℝ (affineSpan ℝ (faceOf a b J)).direction ≤ d - J.card := by
    rw [← hker_fin]
    refine Submodule.finrank_mono ?_
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro y ⟨x, hx, z, hz, rfl⟩
    rw [hker_eq]
    intro i hi
    show ⟪a i, x -ᵥ z⟫ = 0
    rw [vsub_eq_sub, inner_sub_right, hx.2 i hi, hz.2 i hi, sub_self]
  -- a direction y which vanishes on J and equals -1 on the tight rows outside J
  have hone_mem : ∃ y : EuclideanSpace ℝ (Fin d),
      (∀ i ∈ J, ⟪a i, y⟫ = 0) ∧ (∀ i ∈ Tv, i ∉ J → ⟪a i, y⟫ = -1) := by
    have hg : ∃ g : ({i : Fin n // i ∈ Tv} → ℝ),
        ∀ i : Fin n, ∀ hi : i ∈ Tv, g ⟨i, hi⟩ = if h : i ∈ J then 0 else -1 := by
      exact ⟨fun i => if h : i.1 ∈ J then 0 else -1, fun i hi => rfl⟩
    obtain ⟨g, hg⟩ := hg
    obtain ⟨y, hy⟩ := hΦsurj g
    refine ⟨y, ?_, ?_⟩
    · intro i hi
      have := congrFun hy ⟨i, hJsub hi⟩
      rw [hg i (hJsub hi)] at this
      simp only [hi, ↓reduceDIte] at this
      simpa [Φ] using this
    · intro i hi hni
      have := congrFun hy ⟨i, hi⟩
      rw [hg i hi] at this
      simp only [hni, ↓reduceDIte] at this
      simpa [Φ] using this
  obtain ⟨y, hyJ, hyT⟩ := hone_mem
  have hnonTv : ∀ i, i ∉ Tv → ⟪a i, v⟫ < b i := by
    intro i hi
    have hlt : ⟪a i, v⟫ ≤ b i := extremePoints_subset hv i
    have hne : ⟪a i, v⟫ ≠ b i := by
      intro heq
      exact hi ((hTvmem i).mpr heq)
    exact lt_of_le_of_ne hlt hne
  -- a small positive t, keeping rows outside Tv strict:
  have hopen_t : IsOpen {t : ℝ | ∀ i ∉ Tv, ⟪a i, v + t • y⟫ < b i} := by
    have hset : {t : ℝ | ∀ i ∉ Tv, ⟪a i, v + t • y⟫ < b i} =
        ⋂ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ Tv),
          {t : ℝ | ⟪a i, v + t • y⟫ < b i} := by
      ext t
      simp
    rw [hset]
    refine isOpen_biInter_finset (fun i hi => ?_)
    refine isOpen_lt ?_ continuous_const
    exact continuous_const.inner (by fun_prop)
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | ∀ i ∉ Tv, ⟪a i, v + t • y⟫ < b i} := by
    intro i hi
    simpa using hnonTv i hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_t 0 hmem0
  set t : ℝ := ε / 2 with htdef
  have htpos : 0 < t := by positivity
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg htpos.le, htdef]
    linarith
  have htcond : ∀ i ∉ Tv, ⟪a i, v + t • y⟫ < b i := hball htball
  -- the point z = v + t y and the small ball around it in the face
  set z : EuclideanSpace ℝ (Fin d) := v + t • y with hzdef
  have hzP : z ∈ faceOf a b J := by
    constructor
    · intro i
      by_cases hiT : i ∈ Tv
      · by_cases hiJ : i ∈ J
        · have hv' : ⟪a i, v⟫ = b i := (hTvmem i).mp hiT
          simp only [hzdef, inner_add_right, inner_smul_right, hyJ i hiJ, smul_eq_mul,
            mul_zero, add_zero, hv']
          exact le_rfl
        · rw [hzdef, inner_add_right, inner_smul_right, hyT i hiT hiJ]
          have hv' : ⟪a i, v⟫ = b i := (hTvmem i).mp hiT
          rw [hv']
          nlinarith
      · rw [hzdef]
        exact le_of_lt (htcond i hiT)
    · intro i hi
      simp only [hzdef, inner_add_right, inner_smul_right, hyJ i hi, smul_eq_mul, mul_zero,
        add_zero]
      exact (hTvmem i).mp (hJsub hi)
  -- openness in w: the conditions are stable for small w
  have hopen_w : IsOpen {w : EuclideanSpace ℝ (Fin d) |
      (∀ i ∈ Tv, i ∉ J → ⟪a i, w⟫ < t) ∧ (∀ i ∉ Tv, ⟪a i, z + w⟫ < b i)} := by
    have hset : {w : EuclideanSpace ℝ (Fin d) |
        (∀ i ∈ Tv, i ∉ J → ⟪a i, w⟫ < t) ∧ (∀ i ∉ Tv, ⟪a i, z + w⟫ < b i)} =
        (⋂ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ Tv ∧ i ∉ J),
            {w : EuclideanSpace ℝ (Fin d) | ⟪a i, w⟫ < t}) ∩
        (⋂ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ Tv),
            {w : EuclideanSpace ℝ (Fin d) | ⟪a i, z + w⟫ < b i}) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => h1 i hi.1 hi.2, fun i hi => h2 i hi⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hiT hiJ => h1 i ⟨hiT, hiJ⟩, fun i hiT => h2 i hiT⟩
    rw [hset]
    refine IsOpen.inter (isOpen_biInter_finset (fun i hi => ?_))
      (isOpen_biInter_finset (fun i hi => ?_))
    · exact isOpen_lt (continuous_const.inner continuous_id) continuous_const
    · refine isOpen_lt ?_ continuous_const
      exact continuous_const.inner (continuous_const.add continuous_id)
  have hmemw0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ {w : EuclideanSpace ℝ (Fin d) |
      (∀ i ∈ Tv, i ∉ J → ⟪a i, w⟫ < t) ∧ (∀ i ∉ Tv, ⟪a i, z + w⟫ < b i)} := by
    constructor
    · intro i _ _
      simpa using htpos
    · intro i hiT
      have := htcond i hiT
      simpa [z] using this
  obtain ⟨ρ, hρ, hwball⟩ := Metric.isOpen_iff.mp hopen_w 0 hmemw0
  -- every w in the kernel is a direction of the affine hull
  have hlower : d - J.card ≤ Module.finrank ℝ (affineSpan ℝ (faceOf a b J)).direction := by
    rw [← hker_fin]
    refine Submodule.finrank_mono ?_
    intro w hw
    have hw' : w ∈ {y : EuclideanSpace ℝ (Fin d) | ∀ i ∈ J, ⟪a i, y⟫ = 0} := by
      rw [← hker_eq]; exact hw
    -- z + s • w lies in the face for small positive s
    have hmem_face : ∀ s : ℝ, 0 < s → s < 1 → ‖s • w‖ < ρ → z + s • w ∈ faceOf a b J := by
      intro s hs hs1 hsρ
      have hsw : s • w ∈ {w : EuclideanSpace ℝ (Fin d) |
          (∀ i ∈ Tv, i ∉ J → ⟪a i, w⟫ < t) ∧ (∀ i ∉ Tv, ⟪a i, z + w⟫ < b i)} :=
        hwball (by rw [Metric.mem_ball, dist_zero_right]; exact hsρ)
      constructor
      · intro i
        by_cases hiT : i ∈ Tv
        · by_cases hiJ : i ∈ J
          · have h1 : ⟪a i, z⟫ = b i := hzP.2 i hiJ
            simp only [inner_add_right, inner_smul_right, hw' i hiJ, mul_zero, add_zero, h1]
            exact le_rfl
          · have h1 : ⟪a i, z⟫ = b i - t := by
              rw [hzdef, inner_add_right, inner_smul_right, hyT i hiT hiJ]
              have hv' : ⟪a i, v⟫ = b i := (hTvmem i).mp hiT
              rw [hv']
              ring
            have hlt : ⟪a i, s • w⟫ < t := hsw.1 i hiT hiJ
            have h3 : s * ⟪a i, w⟫ < t := by
              rw [← inner_smul_right]; exact hlt
            rw [inner_add_right, inner_smul_right, h1]
            linarith
        · have hlt : ⟪a i, z + s • w⟫ < b i := hsw.2 i hiT
          exact le_of_lt hlt
      · intro i hi
        simp only [inner_add_right, inner_smul_right, hw' i hi, mul_zero, add_zero]
        exact hzP.2 i hi
    -- choose s
    have hρ0 : 0 < ρ := hρ
    set s : ℝ := min (1 / 2) (ρ / (‖w‖ + 1)) with hsdef
    have hspos : 0 < s := by
      rw [hsdef]
      refine lt_min (by norm_num) ?_
      positivity
    have hs_lt_one : s < 1 := by
      have : s ≤ 1 / 2 := min_le_left _ _
      linarith
    have hs_norm : ‖s • w‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg hspos.le]
      have hle : s ≤ ρ / (‖w‖ + 1) := min_le_right _ _
      have h1 : s * ‖w‖ ≤ (ρ / (‖w‖ + 1)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg w)
      have h2 : (ρ / (‖w‖ + 1)) * ‖w‖ < ρ := by
        have hpos : 0 < ‖w‖ + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
        nlinarith [norm_nonneg w, hρ]
      linarith
    have hmem1 := hmem_face s hspos hs_lt_one hs_norm
    -- s • w is in the direction
    have hdiff : (z + s • w) - z = s • w := by abel
    have hmemp : z + s • w ∈ faceOf a b J := hmem1
    have hvsub : (z + s • w) -ᵥ z ∈ (affineSpan ℝ (faceOf a b J)).direction :=
      AffineSubspace.vsub_mem_direction (k := ℝ)
        (subset_affineSpan ℝ (faceOf a b J) hmemp)
        (subset_affineSpan ℝ (faceOf a b J) hzP)
    have hsw_dir : s • w ∈ (affineSpan ℝ (faceOf a b J)).direction := by
      simpa [vsub_eq_sub, hdiff] using hvsub
    have hw_dir : w ∈ (affineSpan ℝ (faceOf a b J)).direction := by
      have h2 : s⁻¹ • (s • w) ∈ (affineSpan ℝ (faceOf a b J)).direction :=
        (affineSpan ℝ (faceOf a b J)).direction.smul_mem s⁻¹ hsw_dir
      have h3 : w = s⁻¹ • (s • w) := by
        rw [smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
      rw [h3]
      exact h2
    exact hw_dir
  -- combine
  have hdim : Module.finrank ℝ (affineSpan ℝ (faceOf a b J)).direction = d - J.card :=
    le_antisymm hupper hlower
  exact hdim

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Dimension of faces at a simple vertex.**  At a vertex `v` of a simple polyhedron,
the face cut out by a set `J` of rows tight at `v` has dimension `d - |J|`. -/
theorem solution {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : KleeWalkup67.FiveStep.IsSimple a b) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (J : Finset (Fin n)) (hJ : ∀ i ∈ J, i ∈ KleeWalkup67.FiveStep.TightSet a b v) :
    KleeWalkup67.FiveStep.dim (KleeWalkup67.FiveStep.faceOf a b J) = d - J.card :=
  KleeWalkup67.FiveStep.dim_faceOf_of_subset_tightSet_aux a b hS hv J hJ
