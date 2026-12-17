-- Prove2me | Theorems.hex_04.hex_18.Thm_CrystallinePoints_Pd_exists_fun
-- name    : CrystallinePoints.Pd.exists_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:57:54.891922+00:00
-- url     : https://prove2.me/theorems/0418dfdc-b4a5-5c1a-a841-271e32b8ed34
-- title:
--   Pd: exists fun
-- statement:
--   The Pd construction uses the exists fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/Pull2ChernClassEqZero.lean#L222-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/Pull2ChernClassEqZero.lean#L222-L274

import Mathlib
import Definitions.hex_3f.hex_05.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_H1OnPointsEqZeroOfIsIso
import Definitions.hex_2c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RestrictTrivEqZero
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_8b.hex_ef.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_Pull2ChernClassEqZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_58.hex_09.Thm_GlobalTheory_TupleCover_exists_fun
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {g : ℕ}

theorem CrystallinePoints.Pd.exists_fun (hF : AbelianDeRham.Free) (hB : AbelianDeRham.BaseChange) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {x : HdR A} (hx : x ∈ Fil A) {C : Type} [CommRing C] [Algebra R C]
    {A' : Over (Sp C)} [GrpObj A'] {φ : A'.left ⟶ A.left} (h : IsGrpPullback A' A (spMap (algebraMap R C)) φ)
    (hS : Function.Surjective (toP (A'.hom ≫ 𝟙 _)))
    (hφ : φ ≫ A.hom ≫ 𝟙 _ = (A'.hom ≫ 𝟙 _) ≫ spMap (algebraMap R C)) :
    (∃ X : H1OnPoints (A'.hom ≫ 𝟙 _) →ₗ[C] C, ∀ c : primDR A, X (pullP hφ (toP _ c.1)) = algebraMap R C (x c)) ∧
      ∀ u : H1OnPoints (A'.hom ≫ 𝟙 _), u ∈ Submodule.span C (Set.range fun c : primDR A ↦ pullP hφ (toP _ c.1)) := by sorry
