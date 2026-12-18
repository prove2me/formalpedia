-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_weight_rescale
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:38:26.187811+00:00
-- url     : https://prove2.me/submissions/2f2aba8a-acf2-4e61-ae73-99d8b0d20d3d

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart



namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

set_option linter.unusedSimpArgs false

noncomputable section

namespace ENDRS

/-- `(ζ, b) ↦ (μ ζ, b)`. -/
def baseL (μ : ℝ) (hμ : μ ≠ 0) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((μ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))
    ((μ⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))
    (fun q => by ext <;> simp [smul_smul, inv_mul_cancel₀ hμ, Complex.ofReal_ne_zero.mpr hμ, inv_mul_cancel_left₀, mul_inv_cancel_left₀])
    (fun q => by ext <;> simp [smul_smul, mul_inv_cancel₀ hμ, Complex.ofReal_ne_zero.mpr hμ, inv_mul_cancel_left₀, mul_inv_cancel_left₀])

@[simp] lemma baseL_apply (μ : ℝ) (hμ : μ ≠ 0) (q : ℂ × ℂ) :
    baseL μ hμ q = (μ • q.1, q.2) := rfl

@[simp] lemma baseL_symm_apply (μ : ℝ) (hμ : μ ≠ 0) (q : ℂ × ℂ) :
    (baseL μ hμ).symm q = (μ⁻¹ • q.1, q.2) := rfl

/-- `(ζ, b, P) ↦ (μ ζ, b, μ⁻¹ P)`. -/
def jetL (μ : ℝ) (hμ : μ ≠ 0) :
    (ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) ≃L[ℝ] (ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) :=
  ContinuousLinearEquiv.equivOfInverse
    ((μ • ContinuousLinearMap.fst ℝ ℂ _).prod
      ((ContinuousLinearMap.fst ℝ ℂ _).comp (ContinuousLinearMap.snd ℝ ℂ _) |>.prod
        (μ⁻¹ • (ContinuousLinearMap.snd ℝ ℂ _).comp (ContinuousLinearMap.snd ℝ ℂ _))))
    ((μ⁻¹ • ContinuousLinearMap.fst ℝ ℂ _).prod
      ((ContinuousLinearMap.fst ℝ ℂ _).comp (ContinuousLinearMap.snd ℝ ℂ _) |>.prod
        (μ • (ContinuousLinearMap.snd ℝ ℂ _).comp (ContinuousLinearMap.snd ℝ ℂ _))))
    (fun q => by ext <;> simp [smul_smul, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, Complex.ofReal_ne_zero.mpr hμ, inv_mul_cancel_left₀, mul_inv_cancel_left₀])
    (fun q => by ext <;> simp [smul_smul, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, Complex.ofReal_ne_zero.mpr hμ, inv_mul_cancel_left₀, mul_inv_cancel_left₀])

@[simp] lemma jetL_apply (μ : ℝ) (hμ : μ ≠ 0) (q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) :
    jetL μ hμ q = (μ • q.1, q.2.1, μ⁻¹ • q.2.2) := rfl

lemma fderiv_chart (Φ : ℂ × ℂ → V 1) (c μ : ℝ) (hμ : μ ≠ 0) (z : ℂ) (q : ℂ × ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ => c • Φ (z + (μ : ℂ) * q.1, q.2)) q =
      c • (fderiv ℝ Φ (z + (μ : ℂ) * q.1, q.2)).comp
        ((baseL μ hμ : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) := by
  have h : (fun q : ℂ × ℂ => c • Φ (z + (μ : ℂ) * q.1, q.2)) =
      c • ((fun q' : ℂ × ℂ => Φ ((z, 0) + q')) ∘ (baseL μ hμ)) := by
    funext q
    simp [Complex.real_smul]
  rw [h, fderiv_const_smul_field, Pi.smul_apply, (baseL μ hμ).comp_right_fderiv, fderiv_comp_add_left]
  simp [Complex.real_smul]

lemma graphDbarPoint_rescale (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (μ : ℝ) (hμ : μ ≠ 0) (z : ℂ)
    (w : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) :
    graphDbarPoint (fun q : ℂ × ℂ => c • Φ (z + (μ : ℂ) * q.1, q.2)) Jt w =
      μ • graphDbarPoint Φ Jt (z + (μ : ℂ) * w.1, w.2.1, μ⁻¹ • w.2.2) := by
  obtain ⟨ζ, b, P⟩ := w
  simp only [graphDbarPoint]
  rw [fderiv_chart Φ c μ hμ z (ζ, b)]
  set D := fderiv ℝ Φ (z + (μ : ℂ) * ζ, b)
  set L := baseL μ hμ
  have hP : continuousMultilinearCurryFin1 ℝ ℂ ℂ (μ⁻¹ • P) =
      μ⁻¹ • continuousMultilinearCurryFin1 ℝ ℂ ℂ P := map_smul _ _ _
  rw [hP]
  set P1 := continuousMultilinearCurryFin1 ℝ ℂ ℂ P
  by_cases hD : D.IsInvertible
  · obtain ⟨e, he⟩ := hD
    let E' : (ℂ × ℂ) ≃L[ℝ] V 1 := (L.trans e).trans
      (ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ (V 1))
        (c⁻¹ • ContinuousLinearMap.id ℝ (V 1))
        (fun v => by simp [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc])
        (fun v => by simp [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc]))
    have hE' : c • D.comp (L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) = (E' : (ℂ × ℂ) →L[ℝ] V 1) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [E', ← he]
    rw [hE', ContinuousLinearMap.inverse_equiv, ← he, ContinuousLinearMap.inverse_equiv]
    set y := e.symm (Jt (Φ (z + (μ : ℂ) * ζ, b)) (e (1, μ⁻¹ • P1 1)))
    have hy' : E'.symm (Jt (c • Φ (z + (μ : ℂ) * ζ, b)) (E' (1, P1 1))) = (y.1, μ • y.2) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hJt]
      have hey : e y = Jt (Φ (z + (μ : ℂ) * ζ, b)) (e (1, μ⁻¹ • P1 1)) := by
        simp [y]
      have hE'a : ∀ q : ℂ × ℂ, E' q = c • e (L q) := fun q => rfl
      have hL1 : L (1, P1 1) = μ • (1, μ⁻¹ • P1 1) := by
        rw [baseL_apply]
        simp only [Prod.smul_mk, smul_smul, mul_inv_cancel₀ hμ, one_smul]
      have hL2 : L (y.1, μ • y.2) = μ • y := by
        rw [baseL_apply]
        rfl
      rw [hE'a, hE'a, hL1, hL2]
      simp only [map_smul, hey]
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [hy']
    simp only [ContinuousLinearMap.smul_apply, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    rfl
  · have hD' : ¬ (c • D.comp (L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))).IsInvertible := by
      rintro ⟨e', he'⟩
      apply hD
      refine ⟨L.symm.trans (e'.trans (ContinuousLinearEquiv.equivOfInverse
        (c⁻¹ • ContinuousLinearMap.id ℝ (V 1)) (c • ContinuousLinearMap.id ℝ (V 1))
        (fun v => by simp [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc])
        (fun v => by simp [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc]))), ?_⟩
      refine ContinuousLinearMap.ext fun v => ?_
      have := congrArg (fun F : (ℂ × ℂ) →L[ℝ] V 1 => F (L.symm v)) he'
      simp only [ContinuousLinearEquiv.coe_coe] at this
      simp [this, smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc]
    rw [ContinuousLinearMap.inverse_of_not_isInvertible hD',
      ContinuousLinearMap.inverse_of_not_isInvertible hD]
    simp

lemma fderiv_graphDbarPoint_rescale (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (μ : ℝ) (hμ : μ ≠ 0) (z : ℂ)
    (w : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) :
    fderiv ℝ (graphDbarPoint (fun q : ℂ × ℂ => c • Φ (z + (μ : ℂ) * q.1, q.2)) Jt) w =
      μ • (fderiv ℝ (graphDbarPoint Φ Jt) (z + (μ : ℂ) * w.1, w.2.1, μ⁻¹ • w.2.2)).comp
        ((jetL μ hμ : _ ≃L[ℝ] _) : (ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) →L[ℝ] _) := by
  have h : graphDbarPoint (fun q : ℂ × ℂ => c • Φ (z + (μ : ℂ) * q.1, q.2)) Jt =
      μ • ((fun w' => graphDbarPoint Φ Jt ((z, 0, 0) + w')) ∘ (jetL μ hμ)) := by
    funext w
    rw [graphDbarPoint_rescale Φ Jt c hc hJt μ hμ z w]
    simp [Complex.real_smul]
  rw [h, fderiv_const_smul_field, Pi.smul_apply, (jetL μ hμ).comp_right_fderiv, fderiv_comp_add_left]
  simp [Complex.real_smul]

end ENDRS

open ENDRS in
theorem graphDbarJet_weight_rescale_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (Γ₀ : Finset ℂ) (z : ℂ)
    (hz : z ∉ (Γ₀ : Set ℂ)) (b : ℂ) (X : ℂ [×1]→L[ℝ] ℂ) (Y : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b ((cylWeight Γ₀ z)⁻¹ • X) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y) =
      ((graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).1,
        (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).2 +
          (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm ((fderiv ℝ (cylWeight Γ₀) z).smulRight
            (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
              b X Y).1)) := by
  have hμ0 : 0 < cylWeight Γ₀ z := by
    unfold cylWeight
    refine Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 ?_)
    rintro rfl
    exact hz hw
  set μ := cylWeight Γ₀ z with hμdef
  have hμ : μ ≠ 0 := hμ0.ne'
  have hw1 : cylWeight ∅ = fun _ => (1 : ℝ) := by funext x; simp [cylWeight]
  have hG := graphDbarPoint_rescale Φ Jt c hc hJt μ hμ z (0, b, X)
  have hDG := fderiv_graphDbarPoint_rescale Φ Jt c hc hJt μ hμ z (0, b, X)
  simp only [mul_zero, add_zero] at hG hDG
  simp only [graphDbarJet, hw1, fderiv_const, Pi.zero_apply, one_smul, hG, hDG]
  set G := graphDbarPoint Φ Jt (z, b, μ⁻¹ • X)
  set DG := fderiv ℝ (graphDbarPoint Φ Jt) (z, b, μ⁻¹ • X)
  set Dw := fderiv ℝ (cylWeight Γ₀) z
  ext1
  · rfl
  · simp only
    rw [← map_smul, ← map_add]
    congr 1
    ext1 v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.zero_apply, zero_smul, zero_add, ContinuousLinearEquiv.coe_coe,
      jetL_apply]
    have hX : continuousMultilinearCurryFin1 ℝ ℂ ℂ (μ⁻¹ • X) =
        μ⁻¹ • continuousMultilinearCurryFin1 ℝ ℂ ℂ X := map_smul _ _ _
    have hY : continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ ((μ⁻¹) ^ 2 • Y) =
        (μ⁻¹) ^ 2 • continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ Y :=
      map_smul _ _ _
    rw [hX, hY]
    set X1 := continuousMultilinearCurryFin1 ℝ ℂ ℂ X
    set Y1 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ Y
    have hv : ((μ • v, X1 v, μ⁻¹ • Y1 v) : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) =
        μ • (v, (μ⁻¹ • X1) v, ((μ⁻¹) ^ 2 • Y1) v) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp only [Prod.smul_snd, Prod.smul_fst, ContinuousLinearMap.smul_apply, smul_smul,
          mul_inv_cancel₀ hμ, one_smul]
      · simp only [Prod.smul_snd, ContinuousLinearMap.smul_apply, smul_smul]
        congr 1; field_simp
    rw [hv, map_smul]
    rw [← hμdef]
    have h0 : fderiv ℝ (fun _ : ℂ => (1 : ℝ)) 0 = 0 := fderiv_const_apply _
    rw [h0, ContinuousLinearMap.zero_apply, zero_smul, zero_add]
    module

end

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (Γ₀ : Finset ℂ) (z : ℂ)
    (hz : z ∉ (Γ₀ : Set ℂ)) (b : ℂ) (X : ℂ [×1]→L[ℝ] ℂ) (Y : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b ((cylWeight Γ₀ z)⁻¹ • X) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y) =
      ((graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).1,
        (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).2 +
          (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm ((fderiv ℝ (cylWeight Γ₀) z).smulRight
            (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
              b X Y).1)) :=
  graphDbarJet_weight_rescale_aux Φ Jt c hc hJt Γ₀ z hz b X Y
