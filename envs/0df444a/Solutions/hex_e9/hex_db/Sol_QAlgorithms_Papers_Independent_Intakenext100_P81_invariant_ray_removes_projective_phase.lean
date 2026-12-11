-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P81.invariant_ray_removes_projective_phase
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:43:28.847077+00:00
-- url     : https://prove2.me/submissions/8976e9c8-8727-4eee-ac8b-f4bd9f5d0140

import Definitions.hex_e0.hex_6c.Def_QAlgorithms_Papers_Independent_Intakenext100_P81

noncomputable section

open scoped BigOperators ComplexConjugate Manifold ContDiff

namespace QAlgorithms.Papers.Independent.Intakenext100.P81

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scalar multiplication by a unit-modulus complex number, as a linear isometry equivalence. -/
def scalarUnitary (a : ℂ) (ha : ‖a‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { toFun := fun v => a • v
      map_add' := fun x y => smul_add a x y
      map_smul' := fun r x => by simp [smul_smul, mul_comm]
      invFun := fun v => (starRingEnd ℂ a) • v
      left_inv := fun x => by
        simp only [smul_smul]
        have h1 : (starRingEnd ℂ a) * a = 1 := by
          rw [Complex.conj_mul', ha]; simp
        rw [h1, one_smul]
      right_inv := fun x => by
        simp only [smul_smul]
        have h1 : a * (starRingEnd ℂ a) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
        rw [h1, one_smul] }
  norm_map' := fun x => by simp [norm_smul, ha]

@[simp] lemma scalarUnitary_apply (a : ℂ) (ha : ‖a‖ = 1) (v : H) :
    scalarUnitary a ha v = a • v := rfl

@[simp] lemma scalarUnitary_symm_apply (a : ℂ) (ha : ‖a‖ = 1) (v : H) :
    (scalarUnitary a ha).symm v = (starRingEnd ℂ a) • v := rfl

end QAlgorithms.Papers.Independent.Intakenext100.P81

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G]
    [T2Space G] [SecondCountableTopology G]
    (U : G → H ≃ₗᵢ[ℂ] H)
    (c : G → ℂ) (multiplier : G → G → ℂ) (vac : H)
    (hnorm : ‖vac‖ = 1) (hc : ∀ g, ‖c g‖ = 1)
    (hmultiplier : ∀ g h, ‖multiplier g h‖ = 1)
    (hprojective : ∀ g h v, U g (U h v) = multiplier g h • U (g * h) v)
    (hfixedRay : ∀ g, U g vac = c g • vac) :
    (∀ g h, multiplier g h = c g * c h / c (g * h)) ∧
    ∃ improved : G →* (H ≃ₗᵢ[ℂ] H),
      (∀ g v, improved g v = star (c g) • U g v) ∧
      (∀ g, improved g vac = vac) ∧
      (∀ g (O : H →L[ℂ] H),
        QAlgorithms.Papers.Independent.Intakenext100.P81.adjointConjugationCLM (improved g) O =
          QAlgorithms.Papers.Independent.Intakenext100.P81.adjointConjugationCLM (U g) O) := by
  open QAlgorithms.Papers.Independent.Intakenext100.P81 in
  -- nonzero facts
  have hcne : ∀ g, c g ≠ 0 := fun g => by
    have h := hc g
    intro hz; rw [hz, norm_zero] at h; exact one_ne_zero h.symm
  have hvac : vac ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm; exact one_ne_zero hnorm.symm
  have hstar_mul : ∀ g, (starRingEnd ℂ (c g)) * c g = 1 := fun g => by
    rw [Complex.conj_mul', hc g]; simp
  have hmul_star : ∀ g, c g * (starRingEnd ℂ (c g)) = 1 := fun g => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc g]; simp
  -- The multiplier formula, by evaluating the projective law at `vac`.
  have hmult : ∀ g h, multiplier g h = c g * c h / c (g * h) := by
    intro g h
    have h1 := hprojective g h vac
    rw [hfixedRay h, map_smul, hfixedRay g, hfixedRay (g * h)] at h1
    rw [smul_smul, smul_smul] at h1
    have hinj : Function.Injective fun a : ℂ => a • vac := by
      intro a b hab
      have hab' : a • vac = b • vac := hab
      have hsub : (a - b) • vac = 0 := by rw [sub_smul, hab', sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hvac
    have heq := hinj h1
    -- heq : c h * c g = multiplier g h * c (g*h)
    rw [eq_div_iff (hcne (g * h))]
    rw [mul_comm (c h) (c g)] at heq
    exact heq.symm
  -- `U 1` is the scalar `c 1`.
  have hU1 : ∀ v, U 1 v = c 1 • v := by
    intro v
    have h1 := hprojective 1 1 v
    have hm11 : multiplier 1 1 = c 1 := by
      rw [hmult 1 1]; simp [hcne 1]
    rw [hm11] at h1
    have h2 : U 1 (c 1 • v) = c 1 • U 1 v := by rw [map_smul]
    have hinj := (U 1).injective
    exact hinj (by rw [h1, h2]; simp)
  -- The improved homomorphism.
  let improved : G →* (H ≃ₗᵢ[ℂ] H) :=
    { toFun := fun g => (U g).trans
        (scalarUnitary (starRingEnd ℂ (c g)) (by rw [Complex.norm_conj]; exact hc g))
      map_one' := by
        ext v
        simp only [LinearIsometryEquiv.trans_apply, scalarUnitary_apply,
          LinearIsometryEquiv.coe_mul]
        show (starRingEnd ℂ (c 1)) • U 1 v = v
        rw [hU1 v, smul_smul, hstar_mul 1, one_smul]
      map_mul' := by
        intro g h
        ext v
        simp only [LinearIsometryEquiv.trans_apply, scalarUnitary_apply,
          LinearIsometryEquiv.coe_mul, Function.comp_apply]
        show (starRingEnd ℂ (c (g * h))) • U (g * h) v =
          (starRingEnd ℂ (c g)) • U g ((starRingEnd ℂ (c h)) • U h v)
        rw [map_smul, hprojective g h v, hmult g h]
        -- goal: star(c (g*h)) • U (g*h) v =
        --   star(c g) • (star(c h) • (multiplier • U (g*h) v))  (after simp forms)
        rw [smul_smul, smul_smul]
        congr 1
        have h1 : (starRingEnd ℂ (c g)) * ((starRingEnd ℂ (c h)) *
            (c g * c h / c (g * h))) = starRingEnd ℂ (c (g * h)) := by
          have e1 := hstar_mul g
          have e2 := hstar_mul h
          have e3 := hstar_mul (g * h)
          field_simp [hcne (g * h)]
          have step : (starRingEnd ℂ (c g)) * (starRingEnd ℂ (c h)) * c g * c h = 1 := by
            have : (starRingEnd ℂ (c g)) * (starRingEnd ℂ (c h)) * c g * c h =
                ((starRingEnd ℂ (c g)) * c g) * ((starRingEnd ℂ (c h)) * c h) := by ring
            rw [this, e1, e2, mul_one]
          rw [step]
          exact (hmul_star (g * h)).symm
        rw [mul_assoc]; exact h1.symm }
  have himp_apply : ∀ g v, improved g v = star (c g) • U g v := by
    intro g v
    simp [improved, Complex.star_def]
  refine ⟨hmult, improved, himp_apply, ?_, ?_⟩
  · intro g
    rw [himp_apply, hfixedRay g, smul_smul]
    have : star (c g) * c g = 1 := by
      have := hstar_mul g
      rw [Complex.star_def]; exact this
    rw [this, one_smul]
  · intro g O
    ext v
    have hsymm : ∀ w, (improved g).symm w =
        c g • ((U g).symm w) := by
      intro w
      rw [LinearIsometryEquiv.symm_apply_eq]
      -- improved g (c g • (U g).symm w) = w
      rw [himp_apply, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      have hcc : star (c g) * c g = 1 := by
        have := hstar_mul g
        rw [Complex.star_def]; exact this
      rw [hcc, one_smul]
    simp only [adjointConjugationCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    show (improved g).symm (O (improved g v)) = (U g).symm (O (U g v))
    rw [hsymm, himp_apply, map_smul]
    rw [show (U g).symm (star (c g) • O ((U g) v)) = star (c g) • (U g).symm (O ((U g) v)) from map_smul _ _ _]
    rw [smul_smul]
    have hcc : c g * star (c g) = 1 := by
      have := hmul_star g
      rw [Complex.star_def]; exact this
    rw [hcc, one_smul]

end
