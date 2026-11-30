-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.log_det_append_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:37:43.678977+00:00
-- url     : https://prove2.me/submissions/3be53511-250a-4953-ad33-78757b8c9d93

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
import Theorems.hex_1c.hex_2e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_re_le_sq_of_sqrt_le
import Theorems.hex_fa.hex_6b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_det_re_le_mul_prod_diag
import Theorems.hex_1c.hex_99.Thm_ReciprocityTheory_GeometryOfNumbersTheory_det_re_le_of_sub_posSemidef
import Theorems.hex_18.hex_86.Thm_ReciprocityTheory_GeometryOfNumbersTheory_posDef_det_re_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
theorem _root_.solution (h' : HermFam K V') (h : HermFam K V) (α : V' →ₗ[K] V)
    (hα : Function.Injective α) (σ : K →+* ℂ) (A l : ℝ) (hA : 0 < A) (hl : 0 < l) {a m : ℕ}
    (v : Fin a → V') (hv : LinearIndependent K v) (w' : Fin m → V)
    (hu : LinearIndependent K (Fin.append (fun i => α (v i)) w'))
    (hnorm : (((A : ℂ) ^ 2) • h'.gram σ v - h.gram σ (fun i => α (v i))).PosSemidef)
    (hwl : ∀ j, h.nrm σ (w' j) ≤ l) :
    Real.log (h.gram σ (Fin.append (fun i => α (v i)) w')).det.re ≤
      2 * a * Real.log A + Real.log (h'.gram σ v).det.re + 2 * m * Real.log l := by
  set u := Fin.append (fun i => α (v i)) w' with hu_def
  have hαv : LinearIndependent K (fun i => α (v i)) := hv.map' α (LinearMap.ker_eq_bot.mpr hα)
  have hGu : (h.gram σ u).PosDef := h.posDef σ _ u hu
  have hGav : (h.gram σ (fun i => α (v i))).PosDef := h.posDef σ _ _ hαv
  have hGv : (h'.gram σ v).PosDef := h'.posDef σ _ v hv
  have h1 := det_re_le_mul_prod_diag (a := a) (b := m) hGu
  have hsub : (h.gram σ u).submatrix (Fin.castAdd m) (Fin.castAdd m) =
      h.gram σ (fun i => α (v i)) := by
    ext i j; simp [HermFam.gram, u]
  rw [hsub] at h1
  have hdiag : ∀ j, ((h.gram σ u) (Fin.natAdd a j) (Fin.natAdd a j)).re ≤ l ^ 2 := fun j => by
    have := hwl j
    unfold HermFam.nrm at this
    simp only [HermFam.gram, Matrix.of_apply, u, Fin.append_right]
    exact re_le_sq_of_sqrt_le this
  have hdpos : ∀ j, 0 < ((h.gram σ u) (Fin.natAdd a j) (Fin.natAdd a j)).re := fun j =>
    (Complex.pos_iff.mp hGu.diag_pos).1
  have h2 : ∏ j, ((h.gram σ u) (Fin.natAdd a j) (Fin.natAdd a j)).re ≤ (l ^ 2) ^ m := by
    calc _ ≤ ∏ _j : Fin m, l ^ 2 :=
          Finset.prod_le_prod (fun j _ => (hdpos j).le) (fun j _ => hdiag j)
      _ = _ := by simp
  have h3 := det_re_le_of_sub_posSemidef hGav hnorm
  rw [Matrix.det_smul, Fintype.card_fin,
    show ((A : ℂ) ^ 2) ^ a = (((A ^ 2) ^ a : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul] at h3
  have hdu := (posDef_det_re_pos hGu).1
  have hdv := (posDef_det_re_pos hGv).1
  have hprodpos : 0 ≤ ∏ j, ((h.gram σ u) (Fin.natAdd a j) (Fin.natAdd a j)).re :=
    Finset.prod_nonneg fun j _ => (hdpos j).le
  have key : (h.gram σ u).det.re ≤ (A ^ 2) ^ a * (h'.gram σ v).det.re * (l ^ 2) ^ m :=
    h1.trans (mul_le_mul h3 h2 hprodpos (by positivity))
  have := Real.log_le_log hdu key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at this
  simp only [Real.log_pow] at this
  push_cast at this
  linarith
end ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
