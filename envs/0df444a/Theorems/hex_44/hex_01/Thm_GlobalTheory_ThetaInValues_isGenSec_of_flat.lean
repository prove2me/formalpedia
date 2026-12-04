-- Prove2me | Theorems.hex_44.hex_01.Thm_GlobalTheory_ThetaInValues_isGenSec_of_flat
-- name    : GlobalTheory.ThetaInValues.isGenSec_of_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:00.411886+00:00
-- url     : https://prove2.me/theorems/44010ea6-f285-58fb-9084-c8e397571e1c
-- title:
--   Theta In Values: is Gen Sec of flat
-- statement:
--   The Theta In Values construction uses the is Gen Sec of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L29-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowerSectionOfChartFunctions.lean#L29-L78

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues

theorem GlobalTheory.ThetaInValues.isGenSec_of_flat {R F : Type} [CommRing R] [CommRing F] (g : R →+* F) (hg : g.Flat) (P : PolAV (Sp R))
    (th : H0 P.L 1) (hth : ∀ s : H0 P.L 1, ∃ r : R, ∀ j, s.f j = resTop _ (scal P.A.hom r) * th.f j)
    (q : Sp F ⟶ Sp R) (hq : q = Spec.map (CommRingCat.ofHom g)) :
    ∃ th' : LB.Sec (LPow P.A P.L 1 (Over.mk q)), IsGenSec P.A P.L 1 th' ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk q ⊗ P.A).left) (z : Z) (J), Good P.L z J →
        sval (φ := fun _ : Fin 1 => (snd (Over.mk q) P.A).left) (ε := fun _ => 1) th' r z J =
          sval th (r ≫ (snd (Over.mk q) P.A).left) z J := by sorry
