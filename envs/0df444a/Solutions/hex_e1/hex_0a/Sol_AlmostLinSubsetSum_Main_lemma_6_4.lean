-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:47:03.96101+00:00
-- url     : https://prove2.me/submissions/aa6cd705-2b2e-449c-971d-a1252791888a

import Definitions.hex_7b.hex_88.Def_AlmostLinSubsetSum_Main_Geometry

set_option autoImplicit false


open AlmostLinSubsetSum.Main
open scoped BigOperators

private def generators {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  Matrix.mulVecLin (fun j i => v i j)

private theorem generators_apply {d m : ℕ} (v : Fin m → Fin d → ℝ) (c : Fin m → ℝ) :
    generators v c = ∑ i, c i • v i := by
  ext j
  change (∑ i, v i j * c i) = (∑ i, c i • v i) j
  simp [Finset.sum_apply, Pi.smul_apply, mul_comm]

private theorem zonotope_image {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    zonotope Finset.univ v = generators v '' Set.Icc 0 1 := by
  ext x
  simp only [zonotope, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc, generators_apply]
  constructor
  · rintro ⟨c, h, rfl⟩
    exact ⟨c, ⟨fun i => (h i (Finset.mem_univ i)).1, fun i => (h i (Finset.mem_univ i)).2⟩, rfl⟩
  · rintro ⟨c, ⟨hl, hh⟩, rfl⟩
    exact ⟨c, fun i _ => ⟨hl i, hh i⟩, rfl⟩

private def extended {d r : ℕ} (F : Matrix (Fin d) (Fin r) ℤ) (ψ : Fin r → ℤ) :
    (Fin r → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun := extMap F ψ
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [extMap, extend, dotProduct_add]
    · simp [extMap, extend, realMap, Matrix.mulVec_add]
  map_smul' a x := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [extMap, extend, dotProduct_smul]
    · simp [extMap, extend, realMap, Matrix.mulVec_smul]

private theorem extend_cast {d r : ℕ} (F : Matrix (Fin d) (Fin r) ℤ) (ψ u : Fin r → ℤ) :
    extMap F ψ (toReal u) = toReal (extendInt (F.mulVec u) (ψ ⬝ᵥ u)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [extMap, extend, extendInt, toReal, dotProduct, Int.cast_sum]
  · simp [extMap, extend, extendInt, realMap, toReal, Matrix.mulVec, dotProduct, Int.cast_sum]


theorem solution {d r m : ℕ} (u : Fin m → Fin r → ℤ)
    (hspan : Submodule.span ℝ (Set.range (fun i => toReal (u i))) = ⊤)
    (F : Matrix (Fin d) (Fin r) ℤ) (hF : Function.Surjective (realMap F))
    (ψ : Fin r → ℤ) (hψ : ∃ k : Fin r → ℝ, realMap F k = 0 ∧ toReal ψ ⬝ᵥ k ≠ 0)
    (t₀ : Fin d → ℤ)
    (ht₀ : toReal t₀ ∈ realMap F '' zonotope Finset.univ (fun i => toReal (u i)))
    (c : ℝ) (hc : 1 ≤ c)
    (hflat : widthFn (fiber (zonotope Finset.univ (fun i => toReal (u i))) F (toReal t₀))
      (toReal ψ) ≤ c) :
    -- (i)
    (extMap F ψ '' zonotope Finset.univ (fun i => toReal (u i)) =
        zonotope Finset.univ
          (fun i => toReal (extendInt (F.mulVec (u i)) (ψ ⬝ᵥ u i))) ∧
      proj '' (extMap F ψ '' zonotope Finset.univ (fun i => toReal (u i))) =
        realMap F '' zonotope Finset.univ (fun i => toReal (u i))) ∧
    -- (ii)
    ((interior (extMap F ψ '' zonotope Finset.univ (fun i => toReal (u i)))).Nonempty ∧
      Function.Surjective (extMap F ψ)) ∧
    -- (iii)
    ((∀ y ∈ realMap F '' zonotope Finset.univ (fun i => toReal (u i)),
        {z : ℝ | extend y z ∈ extMap F ψ '' zonotope Finset.univ (fun i => toReal (u i))} =
          Set.Icc (psiMinus (zonotope Finset.univ (fun i => toReal (u i))) F ψ y)
            (psiPlus (zonotope Finset.univ (fun i => toReal (u i))) F ψ y)) ∧
      ConvexOn ℝ (realMap F '' zonotope Finset.univ (fun i => toReal (u i)))
        (psiMinus (zonotope Finset.univ (fun i => toReal (u i))) F ψ) ∧
      ConcaveOn ℝ (realMap F '' zonotope Finset.univ (fun i => toReal (u i)))
        (psiPlus (zonotope Finset.univ (fun i => toReal (u i))) F ψ) ∧
      extMap F ψ '' zonotope Finset.univ (fun i => toReal (u i)) =
        {x : Fin (d + 1) → ℝ |
          proj x ∈ realMap F '' zonotope Finset.univ (fun i => toReal (u i)) ∧
          psiMinus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (proj x) ≤
            x (Fin.last d) ∧
          x (Fin.last d) ≤
            psiPlus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (proj x)}) ∧
    -- (iv)
    (0 ≤ psiPlus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (toReal t₀) -
          psiMinus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (toReal t₀) ∧
      psiPlus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (toReal t₀) -
          psiMinus (zonotope Finset.univ (fun i => toReal (u i))) F ψ (toReal t₀) ≤ c) := by
  let Z := zonotope Finset.univ (fun i => toReal (u i))
  let E := extended F ψ
  let L := Matrix.mulVecLin (F.map fun z : ℤ => (z : ℝ))
  let p : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => toReal ψ ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have projE (x : Fin r → ℝ) : proj (E x) = L x := by
    change proj (extend (L x) (p x)) = L x
    simp [proj, extend]
  have lastE (x : Fin r → ℝ) : E x (Fin.last d) = p x := by
    change extend (L x) (p x) (Fin.last d) = p x
    simp [extend]
  have imgZ : E '' Z =
      zonotope Finset.univ (fun i => toReal (extendInt (F.mulVec (u i)) (ψ ⬝ᵥ u i))) := by
    ext x
    constructor
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (extend_cast F ψ (u i))
    · rintro ⟨c, hc, rfl⟩
      refine ⟨∑ i, c i • toReal (u i), ⟨c, hc, rfl⟩, ?_⟩
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (extend_cast F ψ (u i))
  have hproj : proj '' (E '' Z) = L '' Z := by
    rw [Set.image_image]
    exact congrArg (· '' Z) (funext projE)
  have surjE : Function.Surjective E := by
    obtain ⟨k, hk, hp⟩ := hψ
    intro x
    obtain ⟨u, hu⟩ := hF (proj x)
    let a := (x (Fin.last d) - p u) / p k
    refine ⟨u + a • k, ?_⟩
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [lastE, map_add, map_smul]
      change p u + (x (Fin.last d) - p u) / p k * p k = x (Fin.last d)
      have hk' : p k ≠ 0 := hp
      field_simp
      <;> ring
    · change proj (E (u + a • k)) j = proj x j
      rw [projE, map_add, map_smul]
      change realMap F k = 0 at hk
      change L k = 0 at hk
      change L u = proj x at hu
      rw [hk, hu, smul_zero, add_zero]
  let M := generators (fun i => toReal (u i))
  have surjM : Function.Surjective M := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by rw [generators_apply]; simp [Pi.single_apply]⟩
  have hZ : Z = M '' Set.Icc 0 1 := zonotope_image _
  have hcompact : IsCompact Z := by
    rw [hZ]
    exact isCompact_Icc.image M.continuous_of_finiteDimensional
  have hconv : Convex ℝ Z := by
    rw [hZ]
    exact (convex_Icc _ _).linear_image M
  have hinterior : (interior (E '' Z)).Nonempty := by
    rw [hZ, Set.image_image]
    let U : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo 0 1)
    have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
    have hsub : U ⊆ Set.Icc 0 1 := by
      intro x hx
      exact ⟨fun i => (hx i (Set.mem_univ _)).1.le, fun i => (hx i (Set.mem_univ _)).2.le⟩
    have hnon : U.Nonempty := ⟨fun _ => 1/2, fun _ _ => by constructor <;> norm_num⟩
    have hopen := (E.comp M).isOpenMap_of_finiteDimensional (surjE.comp surjM) U hU
    exact (hnon.image _).mono (interior_maximal (Set.image_mono hsub) hopen)
  let D := L '' Z
  let K (y : Fin d → ℝ) := fiber Z F y
  let H (y : Fin d → ℝ) := p '' K y
  have Kdesc (y : Fin d → ℝ) : K y = Z ∩ L ⁻¹' {y} := rfl
  have Hcompact (y : Fin d → ℝ) : IsCompact (H y) := by
    apply IsCompact.image _ p.continuous_of_finiteDimensional
    rw [Kdesc]
    exact hcompact.inter_right (isClosed_singleton.preimage L.continuous_of_finiteDimensional)
  have Hconv (y : Fin d → ℝ) : Convex ℝ (H y) := by
    apply Convex.linear_image _ p
    rw [Kdesc]
    exact hconv.inter ((convex_singleton y).linear_preimage L)
  have Hnon (y : Fin d → ℝ) (hy : y ∈ D) : (H y).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨p x, x, ⟨hx, rfl⟩, rfl⟩
  have lo (y : Fin d → ℝ) (hy : y ∈ D) : psiMinus Z F ψ y ∈ H y :=
    (Hcompact y).sInf_mem (Hnon y hy)
  have hi (y : Fin d → ℝ) (hy : y ∈ D) : psiPlus Z F ψ y ∈ H y :=
    (Hcompact y).sSup_mem (Hnon y hy)
  have lower (y : Fin d → ℝ) (z : ℝ) (hz : z ∈ H y) : psiMinus Z F ψ y ≤ z :=
    csInf_le (Hcompact y).bddBelow hz
  have upper (y : Fin d → ℝ) (z : ℝ) (hz : z ∈ H y) : z ≤ psiPlus Z F ψ y :=
    le_csSup (Hcompact y).bddAbove hz
  have chars (x : Fin (d + 1) → ℝ) :
      x ∈ E '' Z ↔ x (Fin.last d) ∈ H (proj x) := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨hu, (projE u).symm⟩, (lastE u).symm⟩
    · rintro ⟨u, ⟨hu, h₁⟩, h₂⟩
      refine ⟨u, hu, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact (lastE u).trans h₂
      · change proj (E u) i = proj x i
        rw [projE, show L u = proj x from h₁]
  have Hinterval (y : Fin d → ℝ) (hy : y ∈ D) :
      H y = Set.Icc (psiMinus Z F ψ y) (psiPlus Z F ψ y) :=
    Set.Subset.antisymm (fun z hz => ⟨lower y z hz, upper y z hz⟩)
      ((Hconv y).ordConnected.out (lo y hy) (hi y hy))
  have chord (y : Fin d → ℝ) (hy : y ∈ D) :
      {z : ℝ | extend y z ∈ E '' Z} = Set.Icc (psiMinus Z F ψ y) (psiPlus Z F ψ y) := by
    ext z
    change extend y z ∈ E '' Z ↔ _
    rw [chars]
    simpa [extend, proj] using Set.ext_iff.mp (Hinterval y hy) z
  have comb (x y : Fin d → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      {l h : ℝ} (hl : l ∈ H x) (hh : h ∈ H y) : a • l + b • h ∈ H (a • x + b • y) := by
    obtain ⟨u, ⟨hu, hxu⟩, rfl⟩ := hl
    obtain ⟨v, ⟨hv, hyv⟩, rfl⟩ := hh
    refine ⟨a • u + b • v, ⟨hconv hu hv ha hb hab, ?_⟩, ?_⟩
    · change L (a • u + b • v) = _
      simp only [map_add, map_smul, show L u = x from hxu, show L v = y from hyv]
    · simp only [map_add, map_smul]
  have lowerConvex : ConvexOn ℝ D (psiMinus Z F ψ) := by
    refine ⟨hconv.linear_image L, ?_⟩
    intro x hx y hy a b ha hb hab
    exact lower _ _ (comb x y a b ha hb hab (lo x hx) (lo y hy))
  have upperConcave : ConcaveOn ℝ D (psiPlus Z F ψ) := by
    refine ⟨hconv.linear_image L, ?_⟩
    intro x hx y hy a b ha hb hab
    exact upper _ _ (comb x y a b ha hb hab (hi x hx) (hi y hy))
  have full : E '' Z = {x | proj x ∈ D ∧
      psiMinus Z F ψ (proj x) ≤ x (Fin.last d) ∧
      x (Fin.last d) ≤ psiPlus Z F ψ (proj x)} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hm := (chars (E u)).mp ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu, (projE u).symm⟩, lower _ _ hm, upper _ _ hm⟩
    · rintro ⟨hp, hlo, hhi⟩
      apply (chars x).mpr
      rw [Hinterval _ hp]
      exact ⟨hlo, hhi⟩
  let y₀ := toReal t₀
  have hy₀ : y₀ ∈ D := ht₀
  have hw : psiPlus Z F ψ y₀ - psiMinus Z F ψ y₀ ≤ c := by
    obtain ⟨x, hx, hxlo⟩ := lo y₀ hy₀
    let Q := (fun x => -toReal ψ ⬝ᵥ x) '' K y₀
    have hQ : BddAbove Q := by
      apply IsCompact.bddAbove
      have he : Q = (fun z : ℝ => -z) '' H y₀ := by
        rw [Set.image_image]
        exact congrArg (· '' K y₀) (funext fun x => neg_dotProduct _ _)
      rw [he]
      exact (Hcompact y₀).image continuous_neg
    have hle : -psiMinus Z F ψ y₀ ≤ sSup Q := by
      apply le_csSup hQ
      exact ⟨x, hx, (neg_dotProduct _ _).trans (congrArg Neg.neg hxlo)⟩
    change psiPlus Z F ψ y₀ + sSup Q ≤ c at hflat
    linarith
  exact ⟨⟨imgZ, hproj⟩, ⟨hinterior, surjE⟩, ⟨chord, lowerConvex, upperConcave, full⟩,
    sub_nonneg.mpr (lower _ _ (hi _ hy₀)), hw⟩


