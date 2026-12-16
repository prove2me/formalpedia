-- Prove2me | Theorems.hex_07.hex_0d.Thm_GlobalTheory_Mum_PowData_ExpandPf_formEq_sub
-- name    : GlobalTheory.Mum.PowData.ExpandPf.formEq_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:20:39.096637+00:00
-- url     : https://prove2.me/theorems/070dbe97-0c54-547e-acfb-8adf5597be47
-- title:
--   Expand Pf: form Eq sub
-- statement:
--   The Expand Pf construction uses the form Eq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L184-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L184-L196

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimult
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData GlobalTheory.Mum.PowData.ExpandPf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {K : Type} [Fintype K] {T : Over (Sp R)}
  (x : T ⟶ D.P.A) (y : K → (T ⟶ D.P.A))

theorem GlobalTheory.Mum.PowData.ExpandPf.formEq_sub (w w' : K → ℤ) {U : Type} [CommGroup U] (h : (T.left ⟶ D.P.A.left) → U) :
    (∏ k, h (Sum.elim (lamPts x (∏ i, y i ^ (w + w') i)) (fun k : K × Fin 4 => lamPts x (y k.1) k.2) k) ^
        Sum.elim Oε (fun k : K × Fin 4 => -((w + w') k.1 * Oε k.2)) k) *
      (∏ k, h (Sum.elim (lamPts x (∏ i, y i ^ w i)) (fun k : K × Fin 4 => lamPts x (y k.1) k.2) k) ^
        (-Sum.elim Oε (fun k : K × Fin 4 => -(w k.1 * Oε k.2)) k)) *
      (∏ I : thK, h ((lift (∏ i, y i ^ w i) (lift (∏ i, y i ^ w' i) x)).left ≫ thφ D.P.A (x3 D.P.A) I) ^ (-thε I)) =
    ∏ k, h (Sum.elim (lamPts x (∏ i, y i ^ w' i)) (fun k : K × Fin 4 => lamPts x (y k.1) k.2) k) ^
        Sum.elim Oε (fun k : K × Fin 4 => -(w' k.1 * Oε k.2)) k := by sorry
