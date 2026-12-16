-- Prove2me | Theorems.hex_0e.hex_0f.Thm_GlobalTheory_JetIsotropic_form_props
-- name    : GlobalTheory.JetIsotropic.form_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:21:30.502067+00:00
-- url     : https://prove2.me/theorems/0e0f0993-5906-5f88-b0ec-11de02ee0c68
-- title:
--   Jet Isotropic: form props
-- statement:
--   The Jet Isotropic construction uses the form props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingMorphismUniqueness.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingMorphismUniqueness.lean#L98-L114

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_99.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismUniqueness
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.AbDual GlobalTheory.CechPic GlobalTheory.AbLaw GlobalTheory.Published GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JetIsotropic
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] [IsDomain R] [CharZero R]
  {I : Type} [Fintype I]

theorem GlobalTheory.JetIsotropic.form_props (HR : AbelianDeRham) (X : Obj F 𝔠 (Sp R)) (N : I → Module.End R (HdR X.A)) (hN : admitted X N)
    (c : 𝔠.elt) :
    ∃ φ₀ : HdR X.A →ₗ[R] HdR X.A →ₗ[R] R, IsCorrForm (dp0 R) (𝟙 _) X.A X.A (X.P c) φ₀ ∧
      (∀ x ∈ Fil X.A, ∀ y ∈ Fil X.A, φ₀ x y = 0) ∧ (∀ i x y, φ₀ (N i x) y + φ₀ x (N i y) = 0) ∧
      ∀ i j x y, φ₀ (N i x) (N j y) = 0 := by sorry
