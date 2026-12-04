-- Prove2me | Theorems.hex_39.hex_e4.Thm_P2M_GlobalTheory_T_psiCmp_of_secCmp__eef776e36cde
-- name    : P2M_GlobalTheory_T_psiCmp_of_secCmp__eef776e36cde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:38.004941+00:00
-- url     : https://prove2.me/theorems/39e474d7-58b5-5597-b301-dd692ebf1f6c
-- title:
--   P2 M Global Theory T psi Cmp of sec Cmp  eef776e36cde: P2 M Global Theory T psi Cmp of sec Cmp  eef776e36cde
-- statement:
--   The P2 M Global Theory T psi Cmp of sec Cmp  eef776e36cde construction uses the P2 M Global Theory T psi Cmp of sec Cmp  eef776e36cde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PsiCmpOfSecCmpStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PsiCmpOfSecCmpStatement.lean#L17-L18

import Mathlib
import Definitions.hex_42.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiCmpOfSecCmp
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_e7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiCmpOfSecCmpStatement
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
open GlobalTheory.UU
open GlobalTheory.LN
open GlobalTheory.PsiRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_psiCmp_of_secCmp__eef776e36cde : ∀ (R V : Type) [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] (φ : R →+* V) (D : DegPre R) (D' : DegPre V) (β : D'.P.A.left ⟶ D.P.A.left) (v : LB.Iso D'.P.L (D.P.L.pull β)) (xe : D'.X ≃+ D.X), IsGrpPullback D'.P.A D.P.A (spMap φ) β → v.IsGen → (∀ x, (D'.c x).left ≫ β = spMap φ ≫ (D.c (xe x)).left) → RigCmp φ D D' β v → ∀ (f : ∀ α, SecBT D (𝟙_ _) 1 α) (f' : ∀ α, SecBT D' (𝟙_ _) 1 α), SecCmp D D' β v xe f f' → PsiRel D (𝟙_ _) f → PsiRel D' (𝟙_ _) f' → (∃ j, (f' 0).f j ≠ 0) → ∀ gam : (TK V).left ⟶ (TK R).left, gam ≫ jK R = jK V ≫ spMap φ → PsiCmp D D' β v xe gam := by sorry

alias «GlobalTheory».«T».«psiCmp_of_secCmp'» := P2M_GlobalTheory_T_psiCmp_of_secCmp__eef776e36cde
