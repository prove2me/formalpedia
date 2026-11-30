-- Prove2me | Theorems.hex_24.hex_b2.Thm_GlobalTheory_IsRatioFamily_gs_form
-- name    : GlobalTheory.IsRatioFamily.gs_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:06:25.299893+00:00
-- url     : https://prove2.me/theorems/24b24313-2ac4-40a3-b445-c1aa33e48f46
-- title:
--   Is Ratio Family: gs form
-- statement:
--   The Is Ratio Family construction uses the gs form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L116-L122

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}
variable {s : Fin (m + 1) → H.Sec} {i : Fin (m + 1)} {r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))}

theorem GlobalTheory.IsRatioFamily.gs_form (f : X ⟶ Sp R) (hr : IsRatioFamily s i r) {y : X} (hy : y ∈ Out.nonzeroLocus (s i))
    {k : H.ι} (hk : y ∈ H.U k) {F : MvPolynomial (Fin (m + 1)) R} {e : ℕ} (hF : F.IsHomogeneous e) :
    gs (𝟙 X) y _ (eval₂Hom (AbLaw.cst f (H.U k)) (fun j => (s j).f k) F) =
      gs (𝟙 X) y _ ((s i).f k) ^ e * gs (𝟙 X) y _ (eval₂Hom (AbLaw.cst f _) r F) := by sorry
