-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mem_chartOpen_iff_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:44.262007+00:00
-- url     : https://prove2.me/submissions/573df9b0-aa5b-43af-bcdf-fc0eb5e8c32c

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_4e.hex_93.Thm_ReciprocityTheory_AnForm_R_evaluation_awayToSection_eq_zero_iff
import Theorems.hex_b1.hex_d7.Thm_ReciprocityTheory_AnForm_R_segreW_prod_update
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p p' : (k : K) → ι k) (y : projX P hP)
    (hy : y ∈ (chartOpen hP p').1) (hc : IsClosed ({y} : Set (projX P hP))) :
    y ∈ (chartOpen hP p).1 ↔ ∀ k, val (toSpecC hP) (chartCoord hP p' ⟨k, p k⟩) y hy ≠ 0 := by
  let _ := segreGraded hP
  classical
  let y₀ : ProjectiveSpectrum (segreGrading P) := y
  have hpr : y₀.asHomogeneousIdeal.toIdeal.IsPrime := y₀.isPrime
  have hy₀ : segreW P p' ∉ y₀.asHomogeneousIdeal.toIdeal := hy
  have hk : ∀ k, val (toSpecC hP) (chartCoord hP p' ⟨k, p k⟩) y hy ≠ 0 ↔
      segreW P (chartUpd p' ⟨k, p k⟩) ∉ y₀.asHomogeneousIdeal.toIdeal := by
    intro k
    have hcc : chartCoord hP p' ⟨k, p k⟩ =
        (Proj.awayToSection (segreGrading P) (segreW P p')).hom (awayCoord hP p' ⟨k, p k⟩) := by
      show (Proj.awayToSection (segreGrading P) (segreW P p')).hom (polyToAway hP p' (X _)) = _
      simp only [polyToAway, coe_eval₂Hom, eval₂_X]
    rw [Ne, val_eq_zero_iff (toSpecC hP) _ y hy hc, hcc]
    exact not_congr (evaluation_awayToSection_eq_zero_iff (segreGrading P) (segreW P p') y hy _)
  simp_rw [hk]
  show segreW P p ∉ y₀.asHomogeneousIdeal.toIdeal ↔ _
  have hrel := segreW_prod_update P p' p
  constructor
  · intro hp k hk'
    apply hp
    have h2 : (∏ j, segreW P (Function.update p' j (p j))) * segreW P p' ∈
        y₀.asHomogeneousIdeal.toIdeal :=
      Ideal.mul_mem_right _ _ (Ideal.IsPrime.prod_mem_iff.2 ⟨k, Finset.mem_univ _, hk'⟩)
    rw [hrel] at h2
    rcases hpr.mem_or_mem h2 with h3 | h3
    · exact h3
    · exact absurd (hpr.mem_of_pow_mem _ h3) hy₀
  · intro hall hp
    have h2 : segreW P p * segreW P p' ^ Fintype.card K ∈ y₀.asHomogeneousIdeal.toIdeal :=
      Ideal.mul_mem_right _ _ hp
    rw [← hrel] at h2
    rcases hpr.mem_or_mem h2 with h3 | h3
    · obtain ⟨k, -, hk'⟩ := Ideal.IsPrime.prod_mem_iff.1 h3
      exact hall k hk'
    · exact hy₀ h3
end ReciprocityTheory.AnForm.R
