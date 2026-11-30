-- Prove2me | solution 1 for GlobalTheory.ProjCone.ringKrullDim_away_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:28.995004+00:00
-- url     : https://prove2.me/submissions/0627ba7f-20ee-42f7-9d9d-c126e3c18c60

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_ProjCone_dehom_surjective
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_ProjCone_dehom_X_self
import Theorems.hex_f1.hex_7b.Thm_GlobalTheory_ProjCone_dehom_eq_zero_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.ProjCone
variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [GradedAlgebra (quotGrading I)]
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjCone
theorem _root_.solution (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ)) (hP : I.IsPrime) (c : σ) (g : ℕ)
    (hg : ringKrullDim (MvPolynomial σ ℂ ⧸ I) ≤ (g + 1 : ℕ)) :
    ringKrullDim (HomogeneousLocalization.Away (quotGrading I) (coord I c)) ≤ g := by
  let φ : (MvPolynomial σ ℂ ⧸ I) →+* HomogeneousLocalization.Away (quotGrading I) (coord I c) :=
    Ideal.Quotient.lift I (dehom I c) (fun F hF => dehom_eq_zero_of_mem I hI c hF)
  have hφ : Function.Surjective φ := fun z => by
    obtain ⟨F, rfl⟩ := dehom_surjective I c z
    exact ⟨Ideal.Quotient.mk I F, rfl⟩
  have h0 : Ideal.Quotient.mk I (X c - 1) ≠ 0 := by
    intro h
    have h1 := homogeneousComponent_mem_of_mem hI (Ideal.Quotient.eq_zero_iff_mem.mp h) 0
    rw [homogeneousComponent_zero] at h1
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using h1
  have hz : φ (Ideal.Quotient.mk I (X c - 1)) = 0 := by
    show dehom I c (X c - 1) = 0
    rw [map_sub, dehom_X_self, map_one, sub_self]
  have h := (ringKrullDim_succ_le_of_surjective φ hφ (mem_nonZeroDivisors_of_ne_zero h0) hz).trans hg
  generalize ringKrullDim (HomogeneousLocalization.Away (quotGrading I) (coord I c)) = d at h
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd h (by norm_cast)
    | coe d =>
      norm_cast at h ⊢
      omega
end GlobalTheory.ProjCone
