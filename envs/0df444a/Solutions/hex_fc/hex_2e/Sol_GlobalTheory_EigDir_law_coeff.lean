-- Prove2me | solution 1 for GlobalTheory.EigDir.law_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:33:38.153692+00:00
-- url     : https://prove2.me/submissions/3c8ddfb3-70e2-4b48-892b-3de109042a8e

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Theorems.hex_bd.hex_72.Thm_P2M_GlobalTheory_EigDir_coeff_single_subst__e2c92bb56a87
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigDir
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FrameTangent
variable {S : Type} [CommRing S] {d : ℕ}
namespace GlobalTheory.EigDir
theorem _root_.solution (G : Germ.FGLaw S d) (i j : Fin d) (k : Fin 2) :
    MvPowerSeries.coeff (Finsupp.single (k, j) 1) (G.F i) = if j = i then 1 else 0 := by
  have hX : ∀ (p q : Fin 1 × Fin d), MvPowerSeries.coeff (Finsupp.single p 1)
      (MvPowerSeries.X q : MvPowerSeries (Fin 1 × Fin d) S) = if p = q then 1 else 0 := by
    intro p q
    rw [MvPowerSeries.coeff_X]
    by_cases h : p = q
    · simp [h]
    · rw [if_neg, if_neg h]
      intro h'
      exact h (Finsupp.single_left_injective one_ne_zero h')
  have hX2 : ∀ (p q : Fin 2 × Fin d), MvPowerSeries.coeff (Finsupp.single p 1)
      (MvPowerSeries.X q : MvPowerSeries (Fin 2 × Fin d) S) = if p = q then 1 else 0 := by
    intro p q
    rw [MvPowerSeries.coeff_X]
    by_cases h : p = q
    · simp [h]
    · rw [if_neg, if_neg h]
      intro h'
      exact h (Finsupp.single_left_injective one_ne_zero h')

  have h1 : MvPowerSeries.coeff (Finsupp.single ((1 : Fin 2), j) 1) (G.F i) = if j = i then 1 else 0 := by
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1)) (G.unit i)
    unfold Germ.ev at h
    rw [coeff_single_subst' _ (by
      rintro ⟨k, l⟩; fin_cases k <;> simp [Germ.pt])] at h
    rw [hX] at h
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, zero_add, Germ.pt, hX,
      Prod.mk.injEq, true_and, mul_ite, _root_.mul_one] at h
    simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using h
  have h0 : MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), j) 1) (G.F i) = if j = i then 1 else 0 := by

    have h := congrArg (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), j) 1)) (G.comm i)
    unfold Germ.ev at h
    rw [coeff_single_subst' _ (by
      rintro ⟨k, l⟩; fin_cases k <;> simp [Germ.pt])] at h
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Germ.pt, hX2, Prod.mk.injEq, mul_ite, _root_.mul_one, mul_zero] at h
    rw [← h1, ← h]
    simp [Finset.sum_ite_eq]
  fin_cases k
  · exact h0
  · exact h1
end GlobalTheory.EigDir
