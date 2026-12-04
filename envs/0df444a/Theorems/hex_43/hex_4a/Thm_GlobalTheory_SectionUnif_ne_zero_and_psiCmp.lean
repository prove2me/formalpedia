-- Prove2me | Theorems.hex_43.hex_4a.Thm_GlobalTheory_SectionUnif_ne_zero_and_psiCmp
-- name    : GlobalTheory.SectionUnif.ne_zero_and_psiCmp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:22:40.413478+00:00
-- url     : https://prove2.me/theorems/434a43e7-9878-5e54-9828-b547e8765900
-- title:
--   Section Unif: ne zero and psi Cmp
-- statement:
--   The Section Unif construction uses the ne zero and psi Cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianGenericFibrePolarizationIso.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianGenericFibrePolarizationIso.lean#L114-L139

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibres
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibrewiseNonzeroSectionProdAndBaseChange
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraMore
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianGenericFibrePolarizationIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN GlobalTheory.PsiRing
noncomputable section
open GlobalTheory GlobalTheory.SectionUnif

theorem GlobalTheory.SectionUnif.ne_zero_and_psiCmp (h₁ : Laws) (h₂ : Laws2) {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
    [IsLocalRing V] {I : Ideal R} (hV : CDvr V) {φ : R →+* V} (hφ : Function.Injective φ) {D : DegPre R}
    {D' : DegData V (IsLocalRing.maximalIdeal V)} {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing V))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of V))} [GrpObj G']
    [IsCommMonObj G'] {U : PreU I D A G} {U' : PreU (IsLocalRing.maximalIdeal V) D'.toPre A' G'}
    {U₀ : Unif (IsLocalRing.maximalIdeal V) D' A' G'} {F : G'.left ⟶ G.left} (C : Cmp φ U U' F)
    (hU : Under U' U₀.toUnifPre) (σ : U.SecGT (𝟙_ _) 1) (f : ∀ α, SecBT D (𝟙_ _) 1 α) (hf : U.ExpT (𝟙_ _) 1 σ f)
    (y : (𝟙_ _ ⊗ G).left) (hy : y ∈ nonzeroLocus σ) :
    (∀ α, ∃ j, (f α).f j ≠ 0) ∧ ∀ psi h, PsiRel (withPsi D psi h) (𝟙_ _) f →
      RigCmp φ (withPsi D psi h) D'.toPre C.β C.v ∧ ∃ gam : (TK V).left ⟶ (TK R).left, gam ≫ jK R = jK V ≫ spMap φ ∧
        PsiCmp (withPsi D psi h) D'.toPre C.β C.v C.xe gam := by sorry
