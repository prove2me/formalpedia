-- Prove2me | solution 1 for GlobalTheory.TorsionExt.proportional_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:06.130488+00:00
-- url     : https://prove2.me/submissions/db9a36ea-0bd9-4edc-941c-42e9c8f8e01c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
namespace GlobalTheory.TorsionExt
theorem _root_.solution {K F V W : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module F W] {a : V →ₛₗ[algebraMap K F] W} (h : IsExtension a) (f g : V →ₗ[K] V)
    (f' g' : W →ₗ[F] W) (hf : ∀ v, f' (a v) = a (f v)) (hg : ∀ v, g' (a v) = a (g v)) :
    (∃ c : K, c ≠ 0 ∧ ∀ v, f v = c • g v) ↔ ∃ c : F, c ≠ 0 ∧ ∀ v, f' v = c • g' v := by
  constructor
  · rintro ⟨c, hc, H⟩
    refine ⟨algebraMap K F c, (map_ne_zero _).2 hc, fun v => ?_⟩
    have e : f' = algebraMap K F c • g' := LinearMap.ext_on h.span (by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.smul_apply, hf, hg, H, map_smulₛₗ])
    rw [e]; rfl
  · rintro ⟨c, hc, H⟩
    obtain ⟨ℓ, hℓ⟩ := (Algebra.linearMap K F).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap K F).injective)
    have h1 : ℓ 1 = 1 := by simpa using LinearMap.congr_fun hℓ 1
    obtain ⟨Λ, hΛ⟩ := h.coord ℓ
    have h2 : ∀ v, Λ (a v) = v := fun v => by
      have := hΛ 1 v
      rwa [one_smul, h1, one_smul] at this
    have h3 : ∀ v, f v = ℓ c • g v := fun v => by
      rw [← hΛ c, ← hg, ← H, hf, h2]
    by_cases h0 : ℓ c = 0
    · refine ⟨1, one_ne_zero, fun v => ?_⟩
      have h4 : f v = 0 := by rw [h3, h0, zero_smul]
      have h5 : a (g v) = 0 := by
        have := H (a v)
        rw [hf, hg, h4, map_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left hc
      rw [h4, ← h2 (g v), h5, map_zero, smul_zero]
    · exact ⟨ℓ c, h0, h3⟩
end GlobalTheory.TorsionExt
