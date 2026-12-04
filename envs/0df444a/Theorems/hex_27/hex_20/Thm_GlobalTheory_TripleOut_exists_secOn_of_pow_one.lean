-- Prove2me | Theorems.hex_27.hex_20.Thm_GlobalTheory_TripleOut_exists_secOn_of_pow_one
-- name    : GlobalTheory.TripleOut.exists_secOn_of_pow_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:41:00.963779+00:00
-- url     : https://prove2.me/theorems/2720498b-8beb-54d0-b305-17d6db808159
-- title:
--   Triple Out: exists sec On of pow one
-- statement:
--   The Triple Out construction uses the exists sec On of pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSecOnOfPowOne.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSecOnOfPowOne.lean#L26-L45

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_25.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsAndLocalRegularity
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_a2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHomExtensionSemiAbelianNormal
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnOfPowOne
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TripleOut
open GlobalTheory.CechPic GlobalTheory.TripleExt

theorem GlobalTheory.TripleOut.exists_secOn_of_pow_one {X : Scheme.{0}} (L : LB X) (V : X.Opens)
    {σ : ∀ j, Γ(X, V ⊓ (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => 1)).U j)}
    (hσ : σ ∈ secOn (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => 1)) V) :
    ∃ θ ∈ secOn L V, ∀ j, X.basicOpen (σ j) ≤ X.basicOpen (θ (j 0)) := by sorry
