-- Prove2me | Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
-- name    : GlobalTheory.DeRham.IsPolForm.pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:37:02.15688+00:00
-- url     : https://prove2.me/theorems/30d1740a-bbf9-5959-953e-c4ab3a0d7329
-- title:
--   Is Pol Form: pull
-- statement:
--   The Is Pol Form construction uses the pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L856-L871
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L856-L871

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (κ : DividedPowers I) (t : S ⟶ Sp R) (A : Over S) [GrpObj A]
variable {κ t A}

theorem GlobalTheory.DeRham.IsPolForm.pull {L : LB A.left} {ψ : LinearMap.BilinForm R (Crys κ t A)}
    (h : IsPolForm κ t A L ψ) {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' : Over S'} [GrpObj A']
    {σ : R →+* R'} {b : S' ⟶ S} {φ : A'.left ⟶ A.left} (m : GrpMor κ t A κ' t' A' σ b φ) :
    ∃ ψ', IsPolForm κ' t' A' (L.pull φ) ψ' ∧
      ∀ x x' y y', m.Corr x x' → m.Corr y y' → ψ' x' y' = σ (ψ x y) := by sorry
