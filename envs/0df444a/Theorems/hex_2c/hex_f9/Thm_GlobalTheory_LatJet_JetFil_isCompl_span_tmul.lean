-- Prove2me | Theorems.hex_2c.hex_f9.Thm_GlobalTheory_LatJet_JetFil_isCompl_span_tmul
-- name    : GlobalTheory.LatJet.JetFil.isCompl_span_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:38:04.579144+00:00
-- url     : https://prove2.me/theorems/2cf96764-5b2a-59c8-8e49-94f8a1d88e3a
-- title:
--   Jet Fil: is Compl span tmul
-- statement:
--   The Jet Fil construction uses the is Compl span tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingGroupMorphismDeRhamLift.lean#L106-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetRingGroupMorphismDeRhamLift.lean#L106-L136

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_8f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingGroupMorphismDeRhamLift
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.JetFil
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] {I : Type} [Fintype I] {n : ℕ}
  {J : JetRing R I n} {X : Obj F 𝔠 (Sp R)}
  {m : GrpMor (dp0 R) (𝟙 _) X.A J.κ (spMap J.π) X.A (algebraMap R J.B) (𝟙 _) (Over.Hom.left (𝟙 X.A))}
attribute [local instance] fintypeIdx
variable {A M : Type*} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

theorem GlobalTheory.LatJet.JetFil.isCompl_span_tmul {p q : Submodule R M} (h : IsCompl p q) :
    IsCompl (Submodule.span A ((fun x ↦ (1 : A) ⊗ₜ[R] x) '' (p : Set M)))
      (Submodule.span A ((fun x ↦ (1 : A) ⊗ₜ[R] x) '' (q : Set M))) := by sorry
