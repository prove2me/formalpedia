-- Prove2me | solution 1 for Auto.extraCancellation_of_capSector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:00:51.182806+00:00
-- url     : https://prove2.me/submissions/ad541556-3458-41aa-a92e-9c980ac58133

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_e9.hex_c9.Thm_Auto_disjoint_capSector_sub
public import Theorems.hex_8e.hex_a1.Thm_Auto_diam_capInterval
public import Theorems.hex_0c.hex_78.Thm_Auto_tenw_le_sub_capInterval
public import Theorems.hex_3c.hex_ee.Thm_Auto_integral_prod_mul_conj_prod_eq_zero
public import Theorems.hex_77.hex_fa.Thm_Auto_disjoint_add_of_disjoint_sub
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
namespace Auto
theorem _root_.solution {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hsep : ∀ i j : Fin M, i ≠ j → 11 * w ≤ |c i - c j|)
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n))) :
    ExtraCancellation (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 3))) (fun n x ↦ f n x) where
  vanish i j k hjk := by
    have hdisj : Disjoint
        (capSector w (capInterval w (c i)) + capSector w (capInterval w (c j)))
        (capSector w (capInterval w (c i)) + capSector w (capInterval w (c k))) := by
      refine disjoint_add_of_disjoint_sub ?_
      exact disjoint_capSector_sub hw (diam_capInterval hw)
        (tenw_le_sub_capInterval hw (hsep k j (Ne.symm hjk)))
    have h := integral_prod_mul_conj_prod_eq_zero (f i) (f j) (f i) (f k)
      (hsupp i) (hsupp j) (hsupp i) (hsupp k) hdisj
    rw [← h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul]
    ring
end Auto
