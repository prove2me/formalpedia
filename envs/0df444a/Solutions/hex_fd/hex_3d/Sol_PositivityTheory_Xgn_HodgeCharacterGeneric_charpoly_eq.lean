-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:05:18.623456+00:00
-- url     : https://prove2.me/submissions/4a542bdc-b49a-413c-b653-cb8de38d2da0

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_35.hex_c4.Thm_PositivityTheory_Xgn_HodgeCharacterGeneric_isInternal
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeCharacterGeneric
open Polynomial GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic TensorProduct
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V]
namespace PositivityTheory.Xgn.HodgeCharacterGeneric
theorem _root_.solution [Fintype (E →+* K)] [FiniteDimensional K V]
    (h : Nat.card (E →+* K) = Module.finrank ℚ E) (ρ : 𝓞 E →+* Module.End K V) :
    (∀ a : 𝓞 E, (ρ a).charpoly =
      ∏ s : E →+* K, (X - Polynomial.C (s (a : E))) ^ Module.finrank K (HT.eigSp ρ s)) ∧
    ∑ s : E →+* K, Module.finrank K (HT.eigSp ρ s) = Module.finrank K V := by
  classical
  let b := (isInternal h ρ).collectedBasis fun s => Module.finBasis K (HT.eigSp ρ s)
  have hb : ∀ i, b i ∈ HT.eigSp ρ i.1 := fun i => (isInternal h ρ).collectedBasis_mem _ i
  refine ⟨fun a => ?_, ?_⟩
  · have hm : LinearMap.toMatrix b b (ρ a) = Matrix.diagonal fun i => i.1 (a : E) := by
      ext i j
      rw [LinearMap.toMatrix_apply, mem_eigSp.1 (hb j) a, map_smul, b.repr_self, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Finsupp.single_apply, Ne.symm hij]
    rw [← LinearMap.charpoly_toMatrix _ b, hm, Matrix.charpoly_diagonal, Fintype.prod_sigma]
    simp
  · rw [Module.finrank_eq_card_basis b]
    simp
end PositivityTheory.Xgn.HodgeCharacterGeneric
